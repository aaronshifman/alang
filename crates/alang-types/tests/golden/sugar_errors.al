; Errors inside sugar are located at the expansion's paths.
;!! resolve.unknown_var d1/body/bind[1]
(def d1 (do 1 lenght 2))
;!! resolve.unknown_var d2/body/let-body
(def d2 (do 1 lenght))
;!! type.mismatch d3/body/bind[0]/arg[1]
(def d3 (do (+ 1 true) 2))
;!! resolve.unknown_var c1/body/cond
(def c1 (cond (lenght 1) (else 2)))
;!! resolve.unknown_var c2/body/else/then
(def c2 (cond (true 1) (false lenght) (else 2)))
;!! resolve.unknown_var c3/body/else
(def c3 (cond (true 1) (else lenght)))
;!! resolve.unknown_var p1/body/arg[0]/head
(def p1 (->> 1 lenght show))
;!! resolve.unknown_var s1/body/arg[1]/arg[0]
(def s1 #f"a{lenght}b")
;!! type.mismatch s2/body/arg[1]/arg[0]
(def s2 #f"a{1}b")
;!! resolve.unknown_var s3/body/arg[1]/arg[0]/head
(def s3 #f"a{(lenght 1)}b")
