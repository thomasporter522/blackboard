prove
or-implies ; (p1 p2 p3 : prop) -> ((p1 | p2) -> p3) -> ((p1 -> p3) & (p2 -> p3))
by
given p1 p2 p3 : prop.
given h ; (p1 | p2) -> p3.
claim s1 ; p1 -> p3 by 
  given h1 ; p1. 
  h (oril (p1 := p1, p2 := p2) h1)
end
claim s2 ; p2 -> p3 by 
  given h2 ; p2. 
  h (orir (p1 := p1, p2 := p2) h2)
end
andi s1 s2
end
?