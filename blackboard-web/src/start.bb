prove
thm ; (p1 p2 : prop) -> and p1 p2 -> and p2 p1
by
given p1 p2 : prop.
given h ; and p1 p2.
suffices lemma ; p1 -> p2 -> and p2 p1 by ande h lemma end
given h1 ; p1. 
given h2 ; p2. 
andi h2 h1 
end
?
