construct 
and (p1 p2 : prop) : prop,
andi ; {p1 p2 : prop} -> p1 -> p2 -> and p1 p2,
ande ; {p1 p2 p : prop} -> and p1 p2 -> (p1 -> p2 -> p) -> p
by
given M : prop. 
given h ; (and (p1 : prop) (p2 : prop) : prop, 
  andi ; {p1 : prop, p2 : prop} -> p1 -> p2 -> and p1 p2, 
  ande ; {p1 : prop, p2 : prop, p : prop} -> and p1 p2 -> (p1 -> p2 -> p) -> p) -> M.
h (and p1 p2 := (p : prop) -> (p1 -> p2 -> p) -> p
  ,
  given {p1 p2 : prop}.
  given h1 ; p1.
  given h2 ; p2.
  given p : prop.
  given h ; p1 -> p2 -> p.
  h h1 h2
  , 
  given {p1 : prop, p2 : prop, p : prop}.
  given h ; (p : prop) -> (p1 -> p2 -> p) -> p.
  h (p := p)
  )
end 
construct 
or (p1 p2 : prop) : prop,
oril ; (p1 p2 : prop) -> p1 -> or p1 p2,
orir ; (p1 p2 : prop) -> p2 -> or p1 p2,
ore ; {p1 p2 p : prop} -> or p1 p2 -> (p1 -> p) -> (p2 -> p) -> p
by 
given M : prop. 
given h ; (or (p1 p2 : prop) : prop,
  oril ; (p1 p2 : prop) -> p1 -> or p1 p2,
  orir ; (p1 p2 : prop) -> p2 -> or p1 p2,
  ore ; {p1 p2 p : prop} -> or p1 p2 -> (p1 -> p) -> (p2 -> p) -> p) -> M.
h (or p1 p2 := (p : prop) -> (p1 -> p) -> (p2 -> p) -> p, 
  given p1 p2 : prop.
  given h1 ; p1.
  given p : prop.
  given h ; p1 -> p.
  given u ; p2 -> p.
  h h1, 
  given p1 p2 : prop.
  given h2 ; p2.
  given p : prop.
  given u ; p1 -> p.
  given h ; p2 -> p.
  h h2, 
  given {p1 : prop, p2 : prop, p : prop}.
  given h ; (p : prop) -> (p1 -> p) -> (p2 -> p) -> p.
  h (p := p)
  )
end
?