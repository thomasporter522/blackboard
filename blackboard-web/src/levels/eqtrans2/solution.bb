prove
eq-double-transitive ; (A : type) -> (a b c d : A) -> 
    a = b -> b = c -> c = d -> a = d
by
given A : type. 
given a b c d : A.
given h1 ; a = b.
given h2 ; b = c.
given h3 ; c = d.
subst (subst h3 (p x := b = x) h2) (p x := a = x) h1
end
?