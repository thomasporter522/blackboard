open Meta 

type meta = Meta.t;

type name = Name(string);

type range = (int, int)

type hyp_index = HypIndex(int, int)
type term_index = Index(int, int)

type subst_args = 
    | EmptySubstArgs 
    | ConsSubstArgs(subst_args, name)

type surface_tele_entry = 
    | SurfaceTeleEntryP(name, surface_tm)
    | SurfaceTeleEntryT(list(name), list(surface_tele_entry), surface_tm)

and surface_subst_entry = 
    | SurfaceSubstEntry(name, subst_args, surface_tm)

and surface_tm =
    | SurfaceProp(range)
    | SurfaceTyp(range)
    | SurfaceIn(surface_tm, surface_tm)
    | SurfaceArrow(list(surface_tele_entry), surface_tm)
    | SurfaceAp(range, name, list(surface_subst_entry))
    | SurfaceMeta(range)
    | SurfaceNonsense;

type meta_stack = 
    | Empty 
    | Wkn(int, meta_stack)
    | Subn(int, subst, meta_stack)

and tm = 
    | Prop
    | Typ 
    | In(tm, tm)
    | Arrow(tele, tm)
    | Ap(term_index, subst)
    | Meta(meta_stack, Option.t(meta))
    | Nonsense

and tele = 
    | EmptyTele
    | ConsP(tele, name, tm)
    | ConsT(tele, name, tele, tm)
    
and subst =
    | EmptySubst
    | ConsSubst(subst, name, subst_args, tm);

type ctx = 
    | Empty 
    | Cons(ctx, tele)

let var(x, y) = Ap(Index(x, y), EmptySubst)

let rec tele_length(te : tele) : int = switch(te) {
    | EmptyTele => 0 
    | ConsP(te, _, _)
    | ConsT(te, _, _, _) => 1 + tele_length(te)
}

let meta_opt_equiv(m1 : Option.t(meta), m2 : Option.t(meta)) = switch(m1, m2) {
    | (None, None) => true 
    | (Some(m1), Some(m2)) => Meta.equiv(m1, m2)
    | _ => false
}

let rec equiv(a1 : tm, a2 : tm) : bool = {
    switch(a1, a2) {
    | (Prop, Prop) => true 
    | (Typ, Typ) => true 
    | (In(a1, a2), In(a3, a4)) => equiv(a1, a3) && equiv(a2, a4)
    | (Arrow(a1, a2), Arrow(a3, a4)) => equiv_tele(a1, a3) && equiv(a2, a4)
    | (Ap(a1, a2), Ap(a3, a4)) => a1 == a3 && equiv_subst(a2, a4)
    | (Meta(ms1, m1), Meta(ms2, m2)) => ms1 == ms2 && meta_opt_equiv(m1, m2)
    | (Prop, _) 
    | (Typ, _) 
    | (In(_), _)
    | (Arrow(_), _)
    | (Ap(_), _)
    | (Nonsense, _)
    | (Meta(_), _) => false
    }
}

and equiv_tele(a1 : tele, a2 : tele) : bool = switch(a1, a2) {
    | (EmptyTele, EmptyTele) => true 
    | (ConsP(a1, _, a2), ConsP(a3, _, a4)) => equiv_tele(a1, a3) && equiv(a2, a4)
    | (ConsT(a1, _, a2, a3), ConsT(a4, _, a5, a6)) => equiv_tele(a1, a4) && equiv_tele(a2, a5) && equiv(a3, a6)
    | (EmptyTele, _)
    | (ConsP(_), _)
    | (ConsT(_), _) => false
}

and equiv_subst_arg(xs1, xs2): bool = switch(xs1, xs2) {
    | (EmptySubstArgs, EmptySubstArgs) => true 
    | (ConsSubstArgs(xs1', _), ConsSubstArgs(xs2', _)) => equiv_subst_arg(xs1', xs2')
    | (EmptySubstArgs, _)
    | (ConsSubstArgs(_), _) => false
}

and equiv_subst(a1 : subst, a2 : subst) : bool = switch(a1, a2) {
    | (EmptySubst, EmptySubst) => true 
    | (ConsSubst(a1, _, a2, a3), ConsSubst(a4, _, a5, a6)) => equiv_subst(a1, a4) && equiv_subst_arg(a2, a5) && equiv(a3, a6)
    | (EmptySubst, _)
    | (ConsSubst(_), _) => false
}

let rec wkn(n : int, t : tm) = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(wkn(n, t1), wkn(n, t2))
    | Arrow(te, t1) => Arrow(wkn_tele(n+1, te), wkn(n+1, t1))
    | Ap(Index(x, y), s1) when x >= n => Ap(Index(x+1, y), wk_subst(n, s1))
    | Ap(Index(x, y), s1) => Ap(Index(x, y), wk_subst(n, s1))
    | Meta(ms, m) => Meta(Wkn(n, ms), m)
    | Nonsense => Nonsense
}

and wkn_tele(n : int, te : tele) = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(wkn_tele(n, te1), y, wkn(n, p))
    | ConsT(te1, y, te2, t) => ConsT(wkn_tele(n, te1), y, wkn_tele(n+1, te2), wkn(n+1, t))
}

and wk_subst(n : int, s : subst) = switch(s) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s', y, arg_names, t) => ConsSubst(wk_subst(n, s'), y, arg_names, wkn(n+1, t))
}

let wk = wkn(0)
let wk_tele = wkn_tele(0)

// let rec sub_shape(s : subst, te : tele) = switch(s, te) {
//     | (Empty, Empty) => true 
//     | (s, ConsP(te', _, _)) => sub_shape(s, te')
//     | (Cons(s', _, te1, _), ConsT(te', _, te2, _)) => sub_shape(s', te') && equiv_tele(te1, te2)
//     | (Empty, _) | (Cons(_), _) => false
// }

let rec subn(n : int, s : subst, t : tm) = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(subn(n, s, t1), subn(n, s, t2))
    | Arrow(te, t1) => 
        let s' = wk_subst(0, s);
        Arrow(subn_tele(n+1, s', te), subn(n+1, s', t1))
    | Ap(Index(x, y), s1) when x > n => Ap(Index(x-1, y), sub_subst(n, s, s1))
    | Ap(Index(x, y), s1) when x < n => Ap(Index(x, y), sub_subst(n, s, s1))
    | Ap(Index(_n, y), s1) =>
        let s1' = sub_subst(n, s, s1);
        sub_ap(s, y, s1')
    | Meta(ms, m) => Meta(Subn(n, s, ms), m)
    | Nonsense => Nonsense
}

and sub_ap(s : subst, y : int, s1' : subst) = switch(s, y) {
    | (ConsSubst(_, _, _, t), 0) => sub(s1', t)
    | (ConsSubst(s', _, _, _), y) => sub_ap(s', y-1, s1')
    | (EmptySubst, _) => failwith("Misaligned sub_ap")
}

and subn_tele(n : int, s : subst, te : tele) = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(subn_tele(n, s, te1), y, subn(n, s, p))
    | ConsT(te1, y, te2, t) => 
        let s' = wk_subst(0, s);
        ConsT(subn_tele(n, s, te1), y, subn_tele(n+1, s', te2), subn(n+1, s', t))
}

and sub_subst(n : int, s : subst, s1 : subst) = switch(s1) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s1', y, arg_names, t) => 
        let s' = wk_subst(0, s);
        ConsSubst(sub_subst(n, s, s1'), y, arg_names, subn(n+1, s', t))
}

and sub(s, t) = subn(0, s, t);
let sub_tele = subn_tele(0)

let rec compatible_args(args , te) : bool = switch(args, te) {
    | (EmptySubstArgs, EmptyTele) => true
    | (args, ConsP(te', _, _)) => compatible_args(args, te')
    | (ConsSubstArgs(args', _), ConsT(te', _, _, _)) => compatible_args(args', te')
    | _ => false
}

type error = string;

type ranged_error = {
    message : error, 
    range : range
}

let err(message, range) : ranged_error = {message, range}

let arrange(a, r) = 
    switch(a) {
    | Ok(n) => Ok(n)
    | Error(e) => Error(err(e, r))
    }

let ( let* ) = (x: result('a, 'b), f: 'a => result('c, 'b)): result('c, 'b) =>
  switch (x) {
  | Ok(x) => f(x)
  | Error(e) => Error(e)
  };

let ( let! ) = (x: result('a, 'b), f: 'b => result('a, 'b)): result('a, 'b) =>
  switch (x) {
  | Ok(x) => Ok(x)
  | Error(e) => f(e)
  };

let rec index_of_name_tele(te : tele, z : name) : result(int, error) = {
    switch(te) {
    | ConsP(te', _, _) => index_of_name_tele(te', z)
    | ConsT(_, z', _, _) when z' == z => Ok(0)
    | ConsT(te', _, _, _) => 
        let* i = index_of_name_tele(te', z);
        Ok(i+1)
    | _ => Error("Unrecognized name")
    }
}

let rec index_of_name(c : ctx, z : name) : result(term_index, error) = {
    switch(c) {
    | Cons(c', te) => 
        switch(index_of_name_tele(te, z)) {
        | Ok(y) => Ok(Index(0, y))
        | Error(_) => 
            let* Index(x, y) = index_of_name(c', z);
            Ok(Index(x+1, y))
        }
    | _ => Error("Unrecognized name")
    }
}

let rec hyp_index_of_name_tele(te : tele, z : name) : result(int, error) = {
    switch(te) {
    | ConsP(_, z', _) when z' == z => Ok(0)
    | ConsP(te', _, _) => 
        let* i = hyp_index_of_name_tele(te', z);
        Ok(i+1)
    | ConsT(te', _, _, _) => hyp_index_of_name_tele(te', z)
    | _ => Error("Unrecognized name")
    }
}

let rec hyp_index_of_name(c : ctx, z : name) : result(hyp_index, error) = {
    switch(c) {
    | Cons(c', te) => 
        switch(hyp_index_of_name_tele(te, z)) {
        | Ok(y) => Ok(HypIndex(0, y))
        | Error(_) => 
            let* HypIndex(x, y) = hyp_index_of_name(c', z);
            Ok(HypIndex(x+1, y))
        }
    | _ => Error("Unrecognized name")
    }
}

let rec lookup_index_prop_tele(te : tele, y : int) : result(tm, error) = switch(te) {
    | ConsP(_, _, p) when y == 0 => Ok(p)
    | ConsP(te', _, _) when y > 0 => lookup_index_prop_tele(te', y-1)
    | ConsT(te', _, _, _) => lookup_index_prop_tele(te', y)
    | _ => Error("Out of bounds")
    }

let rec lookup_index_prop(c : ctx, HypIndex(x, y) : hyp_index) : result(tm, error) = {
    switch(c) {
    | Cons(_, te) when x == 0 => lookup_index_prop_tele(te, y)
    | Cons(c', _) when x > 0 => 
        let* p = lookup_index_prop(c', HypIndex(x-1, y));
        Ok(wk(p))
    | _ => Error("Out of bounds")
    }
}

let rec lookup_index_term_tele(te : tele, y : int) : result((tele, tm), error) =  switch(te) {
    | ConsT(_, _, te, t) when y == 0 => Ok((te, t))
    | ConsT(te', _, _, _) when y > 0 => lookup_index_term_tele(te', y-1)
    | ConsP(te', _, _) => lookup_index_term_tele(te', y)
    | _ => Error("Out of bounds")
    }

let rec lookup_index_term(c : ctx, Index(x, y) : term_index) : result((tele, tm), error) = {
    switch(c) {
    | Cons(_, te) when x == 0 => lookup_index_term_tele(te, y)
    | Cons(c', _) when x > 0 => 
        let* (te, t) = lookup_index_term(c', Index(x-1, y));
        Ok((wkn_tele(1, te), wkn(1, t)))
    | _ => Error("Out of bounds")
    }
}

let tail_of_ctx(c : ctx) : ctx = switch(c) {
    | Empty => failwith("tail of empty context")
    | Cons(c', _) => c'
}

type judgment = J(ctx, tm);

let ctx_of_judgment (j : judgment) : ctx = {
    let J(c, _) = j;
    c
}

let type_of_judgment (j : judgment) : tm = {
    let J(_, p) = j;
    p
}

let rec rename_tele_with_subst_args(te : tele, args : subst_args) : result(tele, error) = switch(te, args) {
    | (EmptyTele, EmptySubstArgs) => Ok(EmptyTele)
    | (ConsP(te', z, p), args) => 
        let* te'' = rename_tele_with_subst_args(te', args);
        Ok(ConsP(te'', z, p));
    | (ConsT(te', _, args_te, ty), ConsSubstArgs(args', z)) => 
        let* te'' = rename_tele_with_subst_args(te', args');
        Ok(ConsT(te'', z, args_te, ty))
    | _ => Error("argument arity error")
}


module MetaMap = Map.Make(Meta);
module MetaSet = Set.Make(Meta);

let rec realize_metas_tm(t : tm, mc : MetaSet.t) : (tm, MetaSet.t) = switch(t) {
    | Prop => (Prop, mc)
    | Typ => (Typ, mc)
    | In(t1, t2) => 
        let (t1', mc1) = realize_metas_tm(t1, mc);
        let (t2', mc2) = realize_metas_tm(t2, mc1);
        (In(t1', t2'), mc2)
    | Arrow(te, t1) =>
        let (te', mc1) = realize_metas_tele(te, mc);
        let (t1', mc2) = realize_metas_tm(t1, mc1);
        (Arrow(te', t1'), mc2)
    | Ap(x, s1) =>
        let (s1', mc1) = realize_metas_subst(s1, mc);
        (Ap(x, s1'), mc1)
    | Meta(ms, Some(m)) => (Meta(ms, Some(m)), mc)
    | Meta(ms, None) => 
        let (ms', mc1) = realize_metas_meta_stack(ms, mc);
        let new_meta = Meta.mint(MetaSet.cardinal(mc1));
        let mc2 = MetaSet.add(new_meta, mc1);
        (Meta(ms', Some(new_meta)), mc2)
    | Nonsense => (Nonsense, mc)
}

and realize_metas_tele(te : tele, mc : MetaSet.t) : (tele, MetaSet.t) = switch(te) {
    | EmptyTele => (EmptyTele, mc)
    | ConsP(te1, y, p) => 
        let (te1', mc1) = realize_metas_tele(te1, mc);
        let (p', mc2) = realize_metas_tm(p, mc1);
        (ConsP(te1', y, p'), mc2)
    | ConsT(te1, y, te2, t) =>
        let (te1', mc1) = realize_metas_tele(te1, mc);
        let (te2', mc2) = realize_metas_tele(te2, mc1);
        let (t', mc3) = realize_metas_tm(t, mc2);
        (ConsT(te1', y, te2', t'), mc3)
}

and realize_metas_subst(s : subst, mc : MetaSet.t) : (subst, MetaSet.t) = switch(s) {
    | EmptySubst => (EmptySubst, mc)
    | ConsSubst(s', y, arg_names, t) => 
        let (s'', mc1) = realize_metas_subst(s', mc);
        let (t', mc2) = realize_metas_tm(t, mc1);
        (ConsSubst(s'', y, arg_names, t'), mc2)
}

and realize_metas_meta_stack(ms : meta_stack, mc : MetaSet.t) : (meta_stack, MetaSet.t) = switch(ms) {
    | Empty => (Empty, mc)
    | Wkn(n, ms) => 
        let (ms', mc1) = realize_metas_meta_stack(ms, mc);
        (Wkn(n, ms'), mc1)
    | Subn(n, s, ms) =>
        let (s', mc1) = realize_metas_subst(s, mc);
        let (ms', mc2) = realize_metas_meta_stack(ms, mc1);
        (Subn(n, s', ms'), mc2)
}

let rec realize_metas_ctx(c : ctx, mc : MetaSet.t) : (ctx, MetaSet.t) = switch(c) {
    | Empty => (Empty, mc)
    | Cons(c, te) => 
        let (c', mc1) = realize_metas_ctx(c, mc);
        let (te', mc2) = realize_metas_tele(te, mc1);
        (Cons(c', te'), mc2)
}

let realize_metas_judgment(J(c, p) : judgment, mc : MetaSet.t) : (judgment, MetaSet.t) = {
    let (c', mc1) = realize_metas_ctx(c, mc);
    let (p', mc2) = realize_metas_tm(p, mc1);
    (J(c', p'), mc2)
}

let meta_opt_mem(m : Option.t(meta), ms : MetaSet.t) : bool = switch(m) {
    | None => true 
    | Some(m) => MetaSet.mem(m, ms)
}

let rec contains_only_metas(ms : MetaSet.t, t : tm) : bool = switch(t) {
    | Prop => true
    | Typ => true
    | In(t1, t2) => contains_only_metas(ms, t1) && contains_only_metas(ms, t2)
    | Arrow(te, t1) => contains_only_metas_tele(ms, te) && contains_only_metas(ms, t1)
    | Ap(_, s1) => contains_only_metas_subst(ms, s1)
    | Meta(mstack, m) => contains_only_metas_meta_stack(ms, mstack) && meta_opt_mem(m, ms)
    | Nonsense => true
}
and contains_only_metas_meta_stack(ms : MetaSet.t, mstack : meta_stack) : bool = switch(mstack) {
    | Empty => true
    | Wkn(_, mstack) => contains_only_metas_meta_stack(ms, mstack)
    | Subn(_, s, mstack) => contains_only_metas_subst(ms, s) && contains_only_metas_meta_stack(ms, mstack)
}

and contains_only_metas_tele(ms : MetaSet.t, te : tele) : bool = switch(te) {
    | EmptyTele => true 
    | ConsP(te1, _, p) => contains_only_metas_tele(ms, te1) && contains_only_metas(ms, p)
    | ConsT(te1, _, te2, t) =>contains_only_metas_tele(ms, te1) && contains_only_metas_tele(ms, te2) && contains_only_metas(ms, t)
}

and contains_only_metas_subst(ms : MetaSet.t, s : subst) : bool = switch(s) {
    | EmptySubst => true 
    | ConsSubst(s', _, _, t) => contains_only_metas_subst(ms, s') && contains_only_metas(ms, t)
}

let rec apply_stack(ms : meta_stack, t : tm) : tm = switch(ms) {
    | Empty => t 
    | Wkn(n, ms) => wkn(n, apply_stack(ms, t))
    | Subn(n, s, ms) => subn(n, s, apply_stack(ms, t))
}

let rec solve_meta_meta(sol : MetaMap.t(tm), ms : meta_stack, m : meta) : tm =  {
    let ms' = solve_meta_meta_stack(sol, ms);
    switch(MetaMap.find_opt(m, sol)) {
    | None => Meta(ms', Some(m))
    | Some(t) => apply_stack(ms', t)
    }
}

and solve_meta_tm(sol : MetaMap.t(tm), t : tm) : tm = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(solve_meta_tm(sol, t1), solve_meta_tm(sol, t2))
    | Arrow(te, t1) => Arrow(solve_meta_tele(sol, te), solve_meta_tm(sol, t1))
    | Ap(Index(x, y), s1) => Ap(Index(x, y), solve_meta_subst(sol, s1))
    | Meta(ms, Some(m))  => solve_meta_meta(sol, ms, m)
    | Meta(ms, None)  => 
        let ms' = solve_meta_meta_stack(sol, ms);
        Meta(ms', None)
    | Nonsense => Nonsense
}

and solve_meta_meta_stack(sol : MetaMap.t(tm), ms : meta_stack) : meta_stack = switch(ms) {
    | Empty => Empty 
    | Wkn(n, ms) => Wkn(n, solve_meta_meta_stack(sol, ms))
    | Subn(n, s, ms) => Subn(n, solve_meta_subst(sol, s), solve_meta_meta_stack(sol, ms))
}

and solve_meta_tele(sol : MetaMap.t(tm), te : tele) = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(solve_meta_tele(sol, te1), y, solve_meta_tm(sol, p))
    | ConsT(te1, y, te2, t) => ConsT(solve_meta_tele(sol, te1), y, solve_meta_tele(sol, te2), solve_meta_tm(sol, t))
}

and solve_meta_subst(sol : MetaMap.t(tm), s : subst) = switch(s) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s', y, arg_names, t) => ConsSubst(solve_meta_subst(sol, s'), y, arg_names, solve_meta_tm(sol, t))
}

let rec solve_meta_ctx(sol : MetaMap.t(tm), c : ctx) : ctx = switch(c) {
    | Empty => Empty
    | Cons(c', te) => Cons(solve_meta_ctx(sol, c'), solve_meta_tele(sol, te))
}

let solve_meta_judgment(sol : MetaMap.t(tm), J(c, p) : judgment) : judgment = 
    J(solve_meta_ctx(sol, c), solve_meta_tm(sol, p))

let (let**) (f : ('a, list('b)), b : 'a => ('c, list('b))) : ('c, list('b)) = {
    let (a, l1) = f;
    let (c, l2) = b(a);
    (c, l1 @ l2)
}

let rec arity_check_relation_args(te : tele, s : subst_args) : bool = switch(te, s) {
    | (EmptyTele, EmptySubstArgs) => true 
    | (ConsP(te', _, _), s) => arity_check_relation_args(te', s)
    | (ConsT(te', _, _, _), ConsSubstArgs(s', _)) =>
        arity_check_relation_args(te', s')
    | _ => false
}

let rec arity_check(c : ctx, t : tm) : bool = switch(t) {
    | Prop => true
    | Typ => true
    | In(a1, a2) => arity_check(c, a1) && arity_check(c, a2)
    | Arrow(te, t1) => arity_check_tele(Cons(c, te), te) && arity_check(Cons(c, te), t1)
    | Ap(i, s1) => 
        switch(lookup_index_term(c, i)) {
        | Error(_) => false 
        | Ok((te, _)) => arity_check_subst(c, s1, te)
        }
    | Meta(_) => true
    | Nonsense => true
}
and arity_check_tele(c : ctx, te : tele) : bool = switch(te) {
    | EmptyTele => true 
    | ConsP(te1, _, p) => arity_check_tele(c, te1) && arity_check(c, p)
    | ConsT(te1, _, te2, t) => arity_check_tele(c, te1) && arity_check_tele(Cons(c, te2), te2) && arity_check(Cons(c, te2), t)
}

and arity_check_subst(c : ctx, s : subst, te : tele) : bool = switch(s, te) {
    | (EmptySubst, EmptyTele) => true 
    | (s, ConsP(te', _, _)) => arity_check_subst(c, s, te')
    | (ConsSubst(s', _, args, t), ConsT(te', _, args_tele, _)) => 
        arity_check(Cons(c, args_tele), t) &&
        arity_check_relation_args(args_tele, args) &&
        arity_check_subst(c, s', te')
    | _ => false
}

let rec arity_check_ctx(c : ctx) : bool = switch(c) {
    | Empty => true
    | Cons(c, te) => arity_check_ctx(c) && arity_check_tele(c, te)
}

let arity_check_judgment(J(c, t) : judgment) : bool = 
    arity_check_ctx(c) && arity_check(c, t)
