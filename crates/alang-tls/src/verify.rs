//! One error classification on every platform (plan A3): `Classified` wraps the platform
//! verifier, and `classify` maps rustls errors to `TlsFail`.

use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::{CertificateError, DigitallySignedStruct, DistinguishedName, Error, SignatureScheme};

use crate::TlsFail;

/// The platform verifier, with the leaf's validity window checked first (so every platform
/// reports an expired or not-yet-valid leaf the same way) and Apple's codes normalised.
#[derive(Debug)]
pub(crate) struct Classified(pub(crate) rustls_platform_verifier::Verifier);

impl ServerCertVerifier for Classified {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        intermediates: &[CertificateDer<'_>],
        server_name: &ServerName<'_>,
        ocsp_response: &[u8],
        now: UnixTime,
    ) -> Result<ServerCertVerified, Error> {
        if let Some((nb, na)) = crate::der::validity(end_entity) {
            let t = now.as_secs() as i64;
            if t > na {
                return Err(Error::InvalidCertificate(CertificateError::Expired));
            }
            if t < nb {
                return Err(Error::InvalidCertificate(CertificateError::NotValidYet));
            }
        }
        self.0
            .verify_server_cert(end_entity, intermediates, server_name, ocsp_response, now)
            .map_err(apple_codes)
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        self.0.verify_tls12_signature(message, cert, dss)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        self.0.verify_tls13_signature(message, cert, dss)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.0.supported_verify_schemes()
    }

    fn requires_raw_public_keys(&self) -> bool {
        self.0.requires_raw_public_keys()
    }

    fn root_hint_subjects(&self) -> Option<&[DistinguishedName]> {
        self.0.root_hint_subjects()
    }
}

/// Security.framework reports a chain to no trusted root as `Other("…: -67843")`
/// (errSecNotTrusted); everywhere else that's `UnknownIssuer`.
#[cfg(target_vendor = "apple")]
fn apple_codes(e: Error) -> Error {
    match &e {
        Error::InvalidCertificate(CertificateError::Other(o))
            if o.to_string().ends_with(": -67843") =>
        {
            Error::InvalidCertificate(CertificateError::UnknownIssuer)
        }
        _ => e,
    }
}

#[cfg(not(target_vendor = "apple"))]
fn apple_codes(e: Error) -> Error {
    e
}

const PREFIX: &str = "invalid peer certificate: ";

fn text(e: &Error) -> String {
    let s = e.to_string();
    match s.strip_prefix(PREFIX) {
        Some(r) => r.to_string(),
        None => s,
    }
}

/// A3's table: which `TlsFail` a rustls error is.
pub fn classify(e: &Error) -> TlsFail {
    match e {
        Error::InvalidCertificate(c) => match c {
            CertificateError::NotValidForName | CertificateError::NotValidForNameContext { .. } => {
                TlsFail::NameMismatch(text(e))
            }
            CertificateError::Expired | CertificateError::ExpiredContext { .. } => TlsFail::Expired,
            CertificateError::NotValidYet | CertificateError::NotValidYetContext { .. } => {
                TlsFail::BadCert("certificate not valid yet".into())
            }
            CertificateError::UnknownIssuer => TlsFail::UntrustedRoot,
            _ => TlsFail::BadCert(text(e)),
        },
        _ => TlsFail::Handshake(text(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table() {
        let cert = |c| Error::InvalidCertificate(c);
        assert_eq!(classify(&cert(CertificateError::Expired)), TlsFail::Expired);
        assert_eq!(
            classify(&cert(CertificateError::UnknownIssuer)),
            TlsFail::UntrustedRoot
        );
        assert_eq!(
            classify(&cert(CertificateError::NotValidYet)),
            TlsFail::BadCert("certificate not valid yet".into())
        );
        match classify(&cert(CertificateError::NotValidForName)) {
            TlsFail::NameMismatch(m) => assert!(!m.starts_with(PREFIX) && !m.is_empty()),
            f => panic!("{f:?}"),
        }
        match classify(&cert(CertificateError::BadSignature)) {
            TlsFail::BadCert(m) => assert!(!m.starts_with(PREFIX) && !m.is_empty()),
            f => panic!("{f:?}"),
        }
        assert!(matches!(
            classify(&Error::General("x".into())),
            TlsFail::Handshake(_)
        ));
    }
}
