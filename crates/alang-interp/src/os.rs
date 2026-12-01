//! The operating-system side of the IO primitives: the same in every `Io`, and mirrored by
//! runtime.c. Errors map to the prelude's `IoError` the same way in both backends.

use std::io::Write;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

/// The prelude's `IoError`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IoErr {
    NotFound,
    PermissionDenied,
    AlreadyExists,
    IsDirectory,
    Other(String),
}

impl From<std::io::Error> for IoErr {
    fn from(e: std::io::Error) -> IoErr {
        use std::io::ErrorKind as K;
        match e.kind() {
            K::NotFound => IoErr::NotFound,
            K::PermissionDenied => IoErr::PermissionDenied,
            K::AlreadyExists => IoErr::AlreadyExists,
            K::IsADirectory => IoErr::IsDirectory,
            // `<strerror> (os error N)`, which runtime.c formats the same way.
            _ => IoErr::Other(e.to_string()),
        }
    }
}

fn utf8(bytes: Vec<u8>) -> Result<String, IoErr> {
    String::from_utf8(bytes).map_err(|_| IoErr::Other("invalid utf-8".into()))
}

pub fn read_file(path: &Path) -> Result<String, IoErr> {
    utf8(read_file_bytes(path)?)
}

/// A NUL in `path` is `(Other "file name contained an unexpected NUL byte")`, from std.
pub fn read_file_bytes(path: &Path) -> Result<Vec<u8>, IoErr> {
    Ok(std::fs::read(path)?)
}

/// Creates or truncates `path` (or appends to it) and writes `s`.
pub fn write_file(path: &Path, s: &str, append: bool) -> Result<(), IoErr> {
    write_file_bytes(path, s.as_bytes(), append)
}

/// Creates or truncates `path` (or appends to it) and writes `b`.
pub fn write_file_bytes(path: &Path, b: &[u8], append: bool) -> Result<(), IoErr> {
    let mut f = std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .append(append)
        .truncate(!append)
        .open(path)?;
    f.write_all(b)?;
    Ok(())
}

/// The prelude's `FileInfo`: size in bytes, whether it is a directory, mtime in ms since the
/// epoch (negative before it).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FileStat {
    pub size: i64,
    pub is_dir: bool,
    pub mtime_ms: i64,
}

/// Entry names, sorted by bytes, without `.` and `..`.
pub fn list_dir(path: &Path) -> Result<Vec<String>, IoErr> {
    let mut names = Vec::new();
    for e in std::fs::read_dir(path)? {
        names.push(utf8(e?.file_name().into_encoded_bytes())?);
    }
    names.sort();
    Ok(names)
}

/// Follows symlinks, like stat(2).
pub fn file_info(path: &Path) -> Result<FileStat, IoErr> {
    let m = std::fs::metadata(path)?;
    let mtime_ms = match m.modified()?.duration_since(UNIX_EPOCH) {
        Ok(d) => d.as_millis() as i64,
        Err(e) => -(e.duration().as_millis() as i64),
    };
    Ok(FileStat {
        size: m.len() as i64,
        is_dir: m.is_dir(),
        mtime_ms,
    })
}

/// The canonical absolute path (realpath(3), as runtime.c): symlinks resolved, `.` and `..`
/// removed; the file must exist. A result that is not UTF-8 is `(Other "invalid utf-8")`.
pub fn real_path(path: &Path) -> Result<String, IoErr> {
    utf8(
        std::fs::canonicalize(path)?
            .into_os_string()
            .into_encoded_bytes(),
    )
}

/// Milliseconds since the Unix epoch.
pub fn wall_ms() -> i64 {
    match SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(d) => d.as_millis() as i64,
        Err(e) => -(e.duration().as_millis() as i64),
    }
}

/// `None` when unset, not UTF-8, or not a valid name (empty, or containing `=` or NUL).
pub fn env_var(name: &str) -> Option<String> {
    if name.is_empty() || name.contains(['=', '\0']) {
        return None;
    }
    std::env::var(name).ok()
}

pub fn cwd() -> Result<String, String> {
    let d = std::env::current_dir().map_err(|e| e.to_string())?;
    d.into_os_string()
        .into_string()
        .map_err(|_| "the working directory is not valid UTF-8".to_string())
}
