use alang_bench::args::{self, Command, RunArgs};
use alang_bench::report::{self, Report};
use alang_bench::run;
use std::io::Write;
use std::path::Path;

const HELP: &str = "usage: alang-bench [run] [run options]\n       alang-bench compare A.json B.json\n\n\
run options:\n  --model M        model name (default sonnet)\n  --runs N         runs per task (default 3)\n  \
--tasks a,b,c    task ids (default all)\n  --claude PATH    claude binary (default claude)\n  \
--alang PATH     alang binary\n  --tasks-dir DIR  default bench/tasks\n  --out DIR        default bench/results\n  \
--turns N        max alang tool calls per run (default 60)\n  --timeout SECS   wall clock per run (default 900)\n  \
--keep DIR       keep each run's directory under DIR/<task>-<run>/\n  --dry-run        print commands, run nothing\n";

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    match args::parse(&argv) {
        Err(e) => {
            eprintln!("alang-bench: {e}");
            std::process::exit(2);
        }
        Ok(Command::Help) => print!("{HELP}"),
        Ok(Command::Run(a)) => run(&a),
        Ok(Command::Compare(a, b)) => match (load(&a), load(&b)) {
            (Ok(a), Ok(b)) => print!("{}", report::compare(&a, &b)),
            (Err(e), _) | (_, Err(e)) => {
                eprintln!("alang-bench: {e}");
                std::process::exit(2);
            }
        },
    }
}

fn load(p: &Path) -> Result<Report, String> {
    let text = std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("{}: {e}", p.display()))
}

fn fail(e: String) -> ! {
    eprintln!("alang-bench: {e}");
    std::process::exit(1);
}

/// Progress to stderr and each finished run appended to the partial file as it ends, so a
/// crash never loses paid runs; the partial file goes once the report is written.
fn run(a: &RunArgs) {
    let date = report::today_utc();
    let partial = report::partial_path(&a.out, &date, &a.model);
    let mut file = None;
    let results = run::run_all(a, &mut |r| {
        let secs = r.wall_ms as f64 / 1000.0;
        eprintln!(
            "{} {}: {}, {} calls, {secs:.1}s",
            r.task,
            r.run,
            r.cause.as_deref().unwrap_or("completed"),
            r.metrics.tool_calls
        );
        if file.is_none() {
            let _ = std::fs::create_dir_all(&a.out);
            file = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&partial)
                .map_err(|e| eprintln!("alang-bench: warning: {}: {e}", partial.display()))
                .ok();
        }
        if let Some(f) = &mut file {
            let line = serde_json::to_string(r).unwrap();
            if let Err(e) = writeln!(f, "{line}").and_then(|()| f.flush()) {
                eprintln!("alang-bench: warning: partial results: {e}");
            }
        }
    })
    .unwrap_or_else(|e| fail(e));
    if a.dry_run {
        return;
    }
    let rep = report::build(&a.model, a, &date, results);
    let (json, md) = report::write(&rep, &a.out).unwrap_or_else(|e| fail(e));
    drop(file);
    let _ = std::fs::remove_file(&partial);
    print!("{}", report::markdown(&rep));
    println!("\n{}\n{}", json.display(), md.display());
}
