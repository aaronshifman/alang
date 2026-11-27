//! The operating-system side of the network builtins (N4), mirrored by runtime.c: host checks,
//! literal parsing, resolution, errno mapping and address text.

use std::net::{IpAddr, SocketAddr, ToSocketAddrs};

use socket2::{Domain, Socket, Type};

/// The prelude's NetError (plan A1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NetErr {
    Refused,
    Reset,
    Unreachable,
    HostNotFound,
    AddrInUse,
    NotAllowed,
    Closed,
    Busy,
    Other(String),
}

impl From<std::io::Error> for NetErr {
    /// Plan A10's errno table; any other error is `(NetOther "<strerror> (os error N)")`.
    fn from(e: std::io::Error) -> NetErr {
        match e.raw_os_error() {
            Some(libc::ECONNREFUSED) => NetErr::Refused,
            Some(libc::ECONNRESET | libc::ECONNABORTED | libc::EPIPE) => NetErr::Reset,
            Some(libc::ENETUNREACH | libc::EHOSTUNREACH | libc::ENETDOWN | libc::EHOSTDOWN) => {
                NetErr::Unreachable
            }
            Some(libc::EADDRINUSE) => NetErr::AddrInUse,
            _ => NetErr::Other(e.to_string()),
        }
    }
}

/// Plan A7: a host the resolver is never asked about.
pub fn malformed_host(h: &str) -> bool {
    h.is_empty() || h.len() > 253 || h.bytes().any(|b| b <= 0x20 || b == 0x7f)
}

/// Plan A9: an IP literal resolves to itself; any other host through getaddrinfo, in resolver
/// order. Zero results is HostNotFound.
pub fn resolve(host: &str) -> Result<Vec<IpAddr>, NetErr> {
    if malformed_host(host) {
        return Err(NetErr::HostNotFound);
    }
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Ok(vec![ip]);
    }
    let addrs: Vec<IpAddr> = (host, 0u16)
        .to_socket_addrs()
        .map_err(|_| NetErr::HostNotFound)?
        .map(|a| a.ip())
        .collect();
    if addrs.is_empty() {
        Err(NetErr::HostNotFound)
    } else {
        Ok(addrs)
    }
}

/// Plan A20: 127.0.0.0/8, ::1, ::ffff:127.0.0.0/104.
pub fn is_loopback(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v) => v.is_loopback(),
        IpAddr::V6(v) => v.is_loopback() || v.to_ipv4_mapped().is_some_and(|m| m.is_loopback()),
    }
}

/// Address text (plan A9): `1.2.3.4`, `::1`. Scope ids are dropped.
pub fn ip_text(ip: IpAddr) -> String {
    ip.to_string()
}

/// `host:port`, IPv6 bracketed (plan A2).
pub fn addr_text(a: SocketAddr) -> String {
    match a {
        SocketAddr::V4(v) => format!("{}:{}", v.ip(), v.port()),
        SocketAddr::V6(v) => format!("[{}]:{}", v.ip(), v.port()),
    }
}

/// A non-blocking, close-on-exec listener on `a` (plan A12).
pub fn listen(a: SocketAddr) -> Result<Socket, NetErr> {
    let s = Socket::new(Domain::for_address(a), Type::STREAM, None)?; // socket2 sets CLOEXEC
    s.set_reuse_address(true)?;
    if a.is_ipv6() {
        s.set_only_v6(true)?;
    }
    s.bind(&a.into())?;
    s.listen(libc::SOMAXCONN)?;
    s.set_nonblocking(true)?;
    Ok(s)
}

/// Starts a non-blocking connect: `Ok(Ok(s))` connected, `Ok(Err(s))` in progress
/// (EINPROGRESS; wait for writability, then `finish_connect`).
pub fn start_connect(a: SocketAddr) -> Result<Result<Socket, Socket>, NetErr> {
    let s = Socket::new(Domain::for_address(a), Type::STREAM, None)?;
    s.set_nonblocking(true)?;
    match s.connect(&a.into()) {
        Ok(()) => Ok(Ok(s)),
        Err(e)
            if e.raw_os_error() == Some(libc::EINPROGRESS)
                || e.kind() == std::io::ErrorKind::WouldBlock =>
        {
            Ok(Err(s))
        }
        Err(e) => Err(e.into()),
    }
}

/// After writability: SO_ERROR.
pub fn finish_connect(s: &Socket) -> Result<(), NetErr> {
    match s.take_error()? {
        Some(e) => Err(e.into()),
        None => Ok(()),
    }
}

/// The socket's local address.
pub fn local_addr(s: &Socket) -> Result<SocketAddr, NetErr> {
    s.local_addr()?
        .as_socket()
        .ok_or_else(|| NetErr::Other("the socket has no IP address".into()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn errno_maps_like_the_runtime() {
        let e = |n| NetErr::from(std::io::Error::from_raw_os_error(n));
        assert_eq!(e(libc::ECONNREFUSED), NetErr::Refused);
        assert_eq!(e(libc::EPIPE), NetErr::Reset);
        assert_eq!(e(libc::EHOSTDOWN), NetErr::Unreachable);
        assert_eq!(e(libc::EADDRINUSE), NetErr::AddrInUse);
        let other = std::io::Error::from_raw_os_error(libc::EACCES).to_string();
        assert_eq!(e(libc::EACCES), NetErr::Other(other));
    }

    #[test]
    fn addresses_print_like_the_runtime() {
        let v6: SocketAddr = "[::1]:80".parse().unwrap();
        assert_eq!(addr_text(v6), "[::1]:80");
        let mapped: IpAddr = "::ffff:1.2.3.4".parse().unwrap();
        assert_eq!(ip_text(mapped), "::ffff:1.2.3.4");
        assert!(is_loopback("::ffff:127.0.0.9".parse().unwrap()));
        assert!(!is_loopback("10.0.0.1".parse().unwrap()));
    }
}
