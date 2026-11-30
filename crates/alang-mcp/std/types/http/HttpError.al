(namespace http)
(data HttpError (Net NetError) (Tls TlsError) (BadUrl) (UnsupportedScheme) (InsecureRedirect) (BadResponse String) (TooLarge) (TooManyRedirects) (BadRequest String))
