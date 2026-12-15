; areas
(eq (geo.area (geo.Circle 2)) 12)
(eq (geo.area (geo.Rect 3 5)) 15)
(eq (geo.area (geo.Square 4)) 16)
(eq (geo.area (geo.Circle 0)) 0)
; perimeters
(eq (geo.perimeter (geo.Circle 5)) 30)
(eq (geo.perimeter (geo.Rect 3 5)) 16)
(eq (geo.perimeter (geo.Square 7)) 28)
(eq (geo.perimeter (geo.Rect 0 9)) 18)
