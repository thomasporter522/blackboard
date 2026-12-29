prove
implication-transitive ; (p1 p2 p3 : prop) -> (p1 -> p2) -> (p2 -> p3) -> (p1 -> p3)
by
given p1 p2 p3 : prop.
given h1 ; p1 -> p2.
given h2 ; p2 -> p3.
given h ; p1.
h2 (h1 h)
end
?