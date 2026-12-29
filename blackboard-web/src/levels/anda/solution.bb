prove
and-associative ; (p1 p2 p3 : prop) -> p1 & (p2 & p3) -> (p1 & p2) & p3
by
given (p1 p2 p3 : prop).
given h ; p1 & (p2 & p3).
suffices lemma ; p1 -> (p2 & p3) -> (p1 & p2) & p3 by ande h lemma end
given h1 ; p1.
given h23 ; p2 & p3.
suffices lemma ; p2 -> p3 -> (p1 & p2) & p3 by ande h23 lemma end
given h2 ; p2.
given h3 ; p3.
andi (andi h1 h2) h3
end
?