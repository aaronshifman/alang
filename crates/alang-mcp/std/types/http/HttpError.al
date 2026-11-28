(namespace http)
(data HttpError (Net NetError) (BadUrl) (UnsupportedScheme) (BadResponse String) (TooLarge) (TooManyRedirects) (BadRequest String))
