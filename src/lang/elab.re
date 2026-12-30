open Kernel.Term 

let consTs (p : plicit, te : tele, zs : list(name), args : tele, t : tm) : tele = {
    let f(acc : tele, z : name) : tele = ConsT(p, acc, z, args, t);
    List.fold_left(f, te, zs)
}

let consSubsts (s : subst, zs : list(name), args : subst_args, t : tm) : subst = {
    let f(acc : subst, z : name) : subst = ConsSubst(acc, z, args, t);
    List.fold_left(f, s, zs)
}

let rec names_of_tele(te : list(surface_tele_entry)) = {
    let f (acc : tele, e : surface_tele_entry) : tele = switch(e) {
    | SurfaceTeleEntryP(z, _) => ConsP(acc, z, Prop) // Prop is a placeholder
    | SurfaceTeleEntryT(p, zs, args, _) => consTs(p, acc, zs, names_of_tele(args), Prop) // Prop is a placeholder
    }
    List.fold_left(f, EmptyTele, te)
}

let rec rename_tele_with_subst_args(te : tele, args : surface_subst_args) : result((tele, subst_args), error) = switch(te, args) {
    | (EmptyTele, EmptySurfaceSubstArgs) => Ok((EmptyTele, EmptySubstArgs))
    | (ConsP(te', z, p), args) => 
        let* (te'', s) = rename_tele_with_subst_args(te', args);
        Ok((ConsP(te'', z, p), s));
    | (ConsT(p, te', _, args_te, ty), ConsSurfaceSubstArgs(args', z)) => 
        let* (te'', s) = rename_tele_with_subst_args(te', args');
        Ok((ConsT(p, te'', z, args_te, ty), ConsSubstArgs(s, z, subst_args_of_tele(args_te))))
    | (EmptyTele, _) => Error(TooManyParams)
    | (_, EmptySurfaceSubstArgs) => Error(TooFewParams)
}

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
            let** su = subst_of_surface(c, r, s, te);
            switch(su) {
            // | None => (Nonsense, [err("Arity error", r)])
            | None => (Nonsense, [])
            | Some(su) => (Ap(n, su), [])
            }
        | Error(_) => (Nonsense, [err(FreeVar(z), r)])
        }
    | SurfaceLevelAp(r, l, s) => 
        let (te, _ty, i) = Result.get_ok(lookup_level_term(c, l));
        let** su = subst_of_surface(c, r, s, te);
        switch(su) {
        | None => (Nonsense, [])
        | Some(su) => (Ap(i, su), [])
        }
    | SurfaceMeta(_) => (Blank, [])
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
    | SurfaceTeleEntryT(p, zs, te, t) =>
        let** acc' = acc;
        let** te' = contained_tele_of_surface(c, te);
        let** t' = tm_of_surface(Cons(c, te'), t);
        (consTs(p, acc', zs, te', t'), [])
    };
    List.fold_left(f, (EmptyTele, []), te)
}

and subst_of_surface(c : ctx, r : range, s : list(surface_subst_entry), te : tele) : (Option.t(subst), list(ranged_error)) = 
    subst_of_surface_rev(c, r, List.rev(s), te)

and subst_of_surface_rev(~root : bool = true, c : ctx, r : range, s : list(surface_subst_entry), te : tele) : (Option.t(subst), list(ranged_error)) = switch(te, s) {
    | (EmptyTele, []) => (Some(EmptySubst), [])
    | (ConsP(te', _, _), s) => subst_of_surface_rev(~root = false, c, r, s, te')
    | (ConsT(Implicit, te', _, args_te, _), s) => 
        let** s' = subst_of_surface_rev(~root = false, c, r, s, te');
        let s3 = {
            let*o s2 = s';
            Some(ConsSubst(s2, Name("_"), subst_args_of_tele(args_te), Blank))
        };
        (s3, [])
    | (ConsT(Explicit, te', _, args_te, _), [SurfaceSubstEntry(z, args, t), ... s']) => 
        let** s'' = subst_of_surface_rev(~root = false, c, r, s', te');
        switch(rename_tele_with_subst_args(args_te, args)) {
        | Error(e) => (None, [err(e, r)])
        | Ok((args_te', args)) => 
            let** t' = tm_of_surface(Cons(c, args_te'), t);
            let s4 : Option.t(subst) = {
                Option.bind(s'', s3 =>
                Some(ConsSubst(s3, z, args, t')))
            };
            (s4, [])
        }
    | (EmptyTele, _) => (None, [err(root ? MoreThanZeroArgs : TooManyArgs, r)])
    | (_, []) => (None, [err(TooFewArgs, r)])
}