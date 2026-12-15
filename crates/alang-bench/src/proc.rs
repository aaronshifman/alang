use std::os::unix::process::CommandExt;
use std::process::{Child, Command, ExitStatus};
use std::time::{Duration, Instant};

pub enum Ended {
    Exited(ExitStatus),
    TimedOut,
    Stopped(String),
}

/// Spawns `cmd` (caller set stdio), polls every 100 ms; kills on `limit`, or when
/// `tick()` returns Some(cause). Always reaps the child.
pub fn run_capped(
    cmd: &mut Command,
    limit: Duration,
    tick: &mut dyn FnMut() -> Option<String>,
) -> std::io::Result<(Ended, Duration)> {
    let start = Instant::now();
    // Its own process group, so a cap kills whatever the child spawned too.
    cmd.process_group(0);
    let mut child = cmd.spawn()?;
    let pgid = child.id() as i32;
    let kill = |child: &mut Child| {
        // SAFETY: plain syscall; the group id is the child's pid, which we have not reaped.
        unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
        let _ = child.kill();
        let _ = child.wait();
    };
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                // Best effort: whatever the child left running in its group (e.g. an
                // `alang serve`) must not outlive it. The group id stays the child's pid
                // while any member is alive; ESRCH (none left) is fine.
                // SAFETY: plain syscall.
                unsafe { libc::kill(-pgid, libc::SIGKILL) };
                return Ok((Ended::Exited(status), start.elapsed()));
            }
            Ok(None) => {}
            Err(e) => {
                kill(&mut child);
                return Err(e);
            }
        }
        let end = if start.elapsed() >= limit {
            Some(Ended::TimedOut)
        } else {
            tick().map(Ended::Stopped)
        };
        if let Some(end) = end {
            kill(&mut child);
            return Ok((end, start.elapsed()));
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sh(s: &str) -> Command {
        let mut c = Command::new("sh");
        c.args(["-c", s]);
        c
    }

    #[test]
    fn exit_status_is_reported() {
        let (e, _) = run_capped(&mut sh("exit 3"), Duration::from_secs(30), &mut || None).unwrap();
        match e {
            Ended::Exited(s) => assert_eq!(s.code(), Some(3)),
            _ => panic!("expected Exited"),
        }
    }

    #[test]
    fn deadline_kills() {
        let (e, took) = run_capped(&mut sh("sleep 30"), Duration::from_millis(300), &mut || {
            None
        })
        .unwrap();
        assert!(matches!(e, Ended::TimedOut));
        assert!(took < Duration::from_secs(5), "{took:?}");
    }

    #[test]
    fn cap_kills_grandchildren() {
        let dir = tempfile::tempdir().unwrap();
        let pidf = dir.path().join("pid");
        let script = format!("sleep 30 & echo $! > {}; sleep 30", pidf.display());
        let (e, _) =
            run_capped(&mut sh(&script), Duration::from_millis(500), &mut || None).unwrap();
        assert!(matches!(e, Ended::TimedOut));
        let pid = std::fs::read_to_string(&pidf).unwrap().trim().to_string();
        // The grandchild may need a moment to be reaped by init after SIGKILL.
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            let alive = Command::new("kill")
                .args(["-0", &pid])
                .stderr(std::process::Stdio::null())
                .status()
                .unwrap()
                .success();
            if !alive {
                break;
            }
            assert!(Instant::now() < deadline, "grandchild {pid} survived");
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    #[test]
    fn exit_kills_leftover_group_members() {
        let dir = tempfile::tempdir().unwrap();
        let pidf = dir.path().join("pid");
        let script = format!("sleep 30 & echo $! > {}; exit 0", pidf.display());
        let (e, _) = run_capped(&mut sh(&script), Duration::from_secs(30), &mut || None).unwrap();
        assert!(matches!(e, Ended::Exited(_)));
        let pid = std::fs::read_to_string(&pidf).unwrap().trim().to_string();
        let deadline = Instant::now() + Duration::from_secs(5);
        while Command::new("kill")
            .args(["-0", &pid])
            .stderr(std::process::Stdio::null())
            .status()
            .unwrap()
            .success()
        {
            assert!(Instant::now() < deadline, "background {pid} survived");
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    #[test]
    fn tick_stops() {
        let mut n = 0;
        let (e, took) = run_capped(&mut sh("sleep 30"), Duration::from_secs(30), &mut || {
            n += 1;
            (n == 2).then(|| "turn_cap".to_string())
        })
        .unwrap();
        match e {
            Ended::Stopped(c) => assert_eq!(c, "turn_cap"),
            _ => panic!("expected Stopped"),
        }
        assert!(took < Duration::from_secs(5), "{took:?}");
    }
}
