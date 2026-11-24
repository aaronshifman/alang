//! The operating-system side of the IO primitives: the same in every `Io`, and mirrored by
//! runtime.c. Errors map to the prelude's `IoError` the same way in both backends.

use std::io::Write;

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

pub fn read_file(path: &str) -> Result<String, IoErr> {
    utf8(std::fs::read(path)?)
}

/// Creates or truncates `path` (or appends to it) and writes `s`.
pub fn write_file(path: &str, s: &str, append: bool) -> Result<(), IoErr> {
    let mut f = std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .append(append)
        .truncate(!append)
        .open(path)?;
    f.write_all(s.as_bytes())?;
    Ok(())
}
