open Kernel.Term 

let consTs (te : tele, zs : list(name), args : tele, t : tm) : tele = {
    let f(acc : tele, z : name) : tele = ConsT(acc, z, args, t);
    List.fold_left(f, te, zs)
}

let consSubsts (s : subst, zs : list(name), args : subst_args, t : tm) : subst = {
    let f(acc : subst, z : name) : subst = ConsSubst(acc, z, args, t);
    List.fold_left(f, s, zs)
}

let rec names_of_tele(te : list(surface_tele_entry)) = {
    let f (acc : tele, e : surface_tele_entry) : tele = switch(e) {
    | SurfaceTeleEntryP(z, _) => ConsP(acc, z, Prop) // Prop is a placeholder
    | SurfaceTeleEntryT(zs, args, _) => consTs(acc, zs, names_of_tele(args), Prop) // Prop is a placeholder
    }
    List.fold_left(f, EmptyTele, te)
}


let rec substable_of_surface_rev(c : ctx, s : list(surface_subst_entry), te : tele) : bool = switch(te, s) {
    | (EmptyTele, []) => true
    | (ConsP(te', _, _), s) => substable_of_surface_rev(c, s, te')
    | (ConsT(te', _, _, _), [_, ... s']) => substable_of_surface_rev(c, s', te')
    | _ => false
}

let substable_of_surface(c : ctx, s : list(surface_subst_entry), te : tele) : bool = substable_of_surface_rev(c, List.rev(s), te)

let rec tm_of_surface (c : ctx, t : surface_tm) : (tm, list(ranged_error)) = switch(t) {
    | SurfaceProp(_) => (Prop, [])
    | SurfaceTyp(_) => (Typ, [])
    | SurfaceIn(t1, t2) => 
        let** t1' = tm_of_surface(c, t1);
        let** t2' = tm_of_surface(c, t2);
        (In(t1', t2'), [])
    | SurfaceArrow(te, p) => 
        let** te' = contained_tele_of_surface(c, te);
        let** p' = tm_of_surface(Cons(c, te'), p);
        (Arrow(te', p'), [])
    | SurfaceAp(r, z, s) => 
        switch(index_of_name(c, z)) {
        | Ok(n) => 
            let (te, _ty) = Result.get_ok(lookup_index_term(c, n));
            if(!substable_of_surface(c, s, te)) {
                (Nonsense, [err("Arity error", r)])
            } else {
                let** su = subst_of_surface(c, s, te);
                (Ap(n, su), [])
            }
        | Error(_) => (Nonsense, [err("Unrecognized name", r)])
        }
    | SurfaceMeta(_) => (Meta(Empty, None), [])
    | SurfaceNonsense => (Nonsense, []);
}
and contained_tele_of_surface(c, te) : (tele, list(ranged_error)) = {
    let cte = names_of_tele(te);
    tele_of_surface(Cons(c, cte), te)
}
and tele_of_surface (c : ctx, te : list(surface_tele_entry)) : (tele, list(ranged_error)) = {
    let f (acc : (tele, list(ranged_error)), e : surface_tele_entry) : (tele, list(ranged_error)) = switch(e) {
    | SurfaceTeleEntryP(z, t) => 
        let** acc' = acc;
        let** t' = tm_of_surface(c, t);
        (ConsP(acc', z, t'), [])
    | SurfaceTeleEntryT(zs, te, t) =>
        let** acc' = acc;
        let** te' = contained_tele_of_surface(c, te);
        let** t' = tm_of_surface(Cons(c, te'), t);
        (consTs(acc', zs, te', t'), [])
    };
    List.fold_left(f, (EmptyTele, []), te)
}

and subst_of_surface(c : ctx, s : list(surface_subst_entry), te : tele) : (subst, list(ranged_error)) = 
    subst_of_surface_rev(c, List.rev(s), te)

and subst_of_surface_rev(c : ctx, s : list(surface_subst_entry), te : tele) : (subst, list(ranged_error)) = switch(te, s) {
    | (EmptyTele, []) => (EmptySubst, [])
    | (ConsP(te', _, _), s) => subst_of_surface_rev(c, s, te')
    | (ConsT(te', _, args_te, _), [SurfaceSubstEntry(z, args, t), ... s']) => 
        let** s'' = subst_of_surface_rev(c, s', te');
        let args_te' = rename_tele_with_subst_args(args_te, args);
        let** t' = tm_of_surface(Cons(c, args_te'), t);
        (ConsSubst(s'', z, args, t'), [])
    | _ => failwith("misalign")
}


// {
//     let f (acc : (subst, list(ranged_error)), SurfaceSubstEntry(z, args, t) : surface_subst_entry) : (subst, list(ranged_error)) = {
//         let** acc' = acc;
//         let** t' = tm_of_surface(Cons(c, failwith("Todo")), t);
//         (ConsSubst(acc', z, args, t'), [])
//     };
//     List.fold_left(f, (EmptySubst, []), s)
// }
