open Kernel.Term 

let consTs (te : tele, zs : list(name), args : tele, t : tm) : tele = {
    let f(acc : tele, z : name) : tele = ConsT(acc, z, args, t);
    List.fold_left(f, te, zs)
}

let consSubsts (s : subst, zs : list(name), args : subst_args, t : tm) : subst = {
    let f(acc : subst, z : name) : subst = ConsSubst(acc, z, args, t);
    List.fold_left(f, s, zs)
}

let names_of_tele(te : list(surface_tele_entry)) = {
    let f (acc : tele, e : surface_tele_entry) : tele = switch(e) {
    | SurfaceTeleEntryP(z, _) => ConsP(acc, z, Prop) // Prop is a placeholder
    | SurfaceTeleEntryT(zs, _, _) => consTs(acc, zs, EmptyTele, Prop) // Empty, Prop are placeholders
    }
    List.fold_left(f, EmptyTele, te)
}

let rec tm_of_surface (c : ctx, mint: int => meta, mc : int, t : surface_tm) : ((tm, int), list(ranged_error)) = switch(t) {
    | SurfaceProp(_) => ((Prop, mc) , [])
    | SurfaceTyp(_) => ((Typ, mc), [])
    | SurfaceIn(t1, t2) => 
        let** (t1', mc1) = tm_of_surface(c, mint, mc, t1);
        let** (t2', mc2) = tm_of_surface(c, mint, mc1, t2);
        ((In(t1', t2'), mc2), [])
    | SurfaceArrow(te, p) => 
        let** (te', mc1) = contained_tele_of_surface(c, mint, mc, te);
        let** (p', mc2) = tm_of_surface(Cons(c, te'), mint, mc1, p);
        ((Arrow(te', p'), mc2), [])
    | SurfaceAp(r, z, s) => 
        let** (s', mc1) = subst_of_surface(c, mint, mc, s);
        switch(index_of_name(c, z)) {
        | Ok(n) =>  ((Ap(n, s'), mc1), [])
        | Error(_) => ((Nonsense, mc1), [err("Unrecognized name", r)])
        }
    | SurfaceMeta(_) => ((Meta(Empty, mint(mc)), mc+1), [])
    | SurfaceNonsense => ((Nonsense, mc), []);
}
and contained_tele_of_surface(c, mint: int => meta, mc : int, te) : ((tele, int), list(ranged_error)) = {
    let cte = names_of_tele(te);
    tele_of_surface(Cons(c, cte), mint, mc, te)
}
and tele_of_surface (c : ctx, mint: int => meta, mc : int, te : list(surface_tele_entry)) : ((tele, int), list(ranged_error)) = {
    let f (acc : ((tele, int), list(ranged_error)), e : surface_tele_entry) : ((tele, int), list(ranged_error)) = switch(e) {
    | SurfaceTeleEntryP(z, t) => 
        let** (acc', mc1) = acc;
        let** (t', mc2) = tm_of_surface(c, mint, mc1, t);
        ((ConsP(acc', z, t'), mc2), [])
    | SurfaceTeleEntryT(zs, te, t) =>
        let** (acc', mc1) = acc;
        let** (te', mc2) = contained_tele_of_surface(c, mint, mc1, te);
        let** (t', mc3) = tm_of_surface(Cons(c, te'), mint, mc2, t);
        ((consTs(acc', zs, te', t'), mc3), [])
    };
    List.fold_left(f, ((EmptyTele, mc), []), te)
}

and subst_of_surface (c : ctx, mint: int => meta, mc : int, s : list(surface_subst_entry)) : ((subst, int), list(ranged_error)) = {
    let f (acc : ((subst, int), list(ranged_error)), SurfaceSubstEntry(z, args, t) : surface_subst_entry) : ((subst, int), list(ranged_error)) = {
        let** (acc', mc1) = acc;
        let** (t', mc2) = tm_of_surface(Cons(c, tele_of_subst_args(args)), mint, mc1, t);
        ((ConsSubst(acc', z, args, t'), mc2), [])
    };
    List.fold_left(f, ((EmptySubst, mc), []), s)
}
