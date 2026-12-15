use std::process::{Command, ExitStatus};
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
    let mut child = cmd.spawn()?;
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok((Ended::Exited(status), start.elapsed()));
        }
        let end = if start.elapsed() >= limit {
            Some(Ended::TimedOut)
        } else {
            tick().map(Ended::Stopped)
        };
        if let Some(end) = end {
            let _ = child.kill();
            let _ = child.wait();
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
