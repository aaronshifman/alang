use alang_bench::args::{self, Command};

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
        Ok(Command::Run(a)) => match alang_bench::run::run_all(&a) {
            Ok(results) => {
                // One JSON line per run until Task 6 writes reports.
                for r in results {
                    println!("{}", serde_json::to_string(&r).unwrap());
                }
            }
            Err(e) => {
                eprintln!("alang-bench: {e}");
                std::process::exit(1);
            }
        },
        Ok(Command::Compare(..)) => {
            eprintln!("alang-bench: not yet implemented");
            std::process::exit(2);
        }
    }
}
