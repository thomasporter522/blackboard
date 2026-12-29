prove
or-commutative ; (p1 p2 : prop) -> p1 | p2 -> p2 | p1
by
given p1 p2 : prop.
given h ; p1 | p2.
ore h (given h1 ; p1. orir (p1 := p2, p2 := p1) h1) (given h2 ; p2. oril (p1 := p2, p2 := p1) h2)
end
?