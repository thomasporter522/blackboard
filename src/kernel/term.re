open Meta 

type meta = Meta.t;

type name = Name(string);

type range = (int, int)

type hyp_index = HypIndex(int, int)
type term_index = Index(int, int)

type surface_subst_args = 
    | EmptySurfaceSubstArgs 
    | ConsSurfaceSubstArgs(surface_subst_args, name)

type plicit = 
    | Implicit 
    | Explicit

type surface_tele_entry = 
    | SurfaceTeleEntryP(name, surface_tm)
    | SurfaceTeleEntryT(plicit, list(name), list(surface_tele_entry), surface_tm)

and surface_subst_entry = 
    | SurfaceSubstEntry(name, surface_subst_args, surface_tm)

and surface_tm =
    | SurfaceProp(range)
    | SurfaceTyp(range)
    | SurfaceIn(surface_tm, surface_tm)
    | SurfaceArrow(list(surface_tele_entry), surface_tm)
    | SurfaceAp(range, name, list(surface_subst_entry))
    | SurfaceMeta(range)
    | SurfaceNonsense;

type subst_args = 
    | EmptySubstArgs 
    | ConsSubstArgs(subst_args, name, subst_args)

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
    | ConsT(plicit, tele, name, tele, tm)
    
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
    | ConsT(_, te, _, _, _) => 1 + tele_length(te)
}

let meta_equiv(m1 : meta, m2 : meta) = Meta.equiv(m1, m2)

let meta_opt_equiv(m1 : Option.t(meta), m2 : Option.t(meta)) = switch(m1, m2) {
    | (None, None) => true 
    | (Some(m1), Some(m2)) => meta_equiv(m1, m2)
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
    | (ConsT(p1, a1, _, a2, a3), ConsT(p2, a4, _, a5, a6)) => p1 == p2 && equiv_tele(a1, a4) && equiv_tele(a2, a5) && equiv(a3, a6)
    | (EmptyTele, _)
    | (ConsP(_), _)
    | (ConsT(_), _) => false
}

and equiv_subst_arg(xs1, xs2): bool = switch(xs1, xs2) {
    | (EmptySubstArgs, EmptySubstArgs) => true 
    | (ConsSubstArgs(xs1', _, xs3), ConsSubstArgs(xs2', _, xs4)) => equiv_subst_arg(xs3, xs4) && equiv_subst_arg(xs1', xs2')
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
    | Ap(Index(x, y), s1) when x >= n => Ap(Index(x+1, y), wkn_subst(n, s1))
    | Ap(Index(x, y), s1) => Ap(Index(x, y), wkn_subst(n, s1))
    | Meta(ms, m) => Meta(Wkn(n, ms), m)
    | Nonsense => Nonsense
}

and wkn_tele(n : int, te : tele) = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(wkn_tele(n, te1), y, wkn(n, p))
    | ConsT(p, te1, y, te2, t) => ConsT(p, wkn_tele(n, te1), y, wkn_tele(n+1, te2), wkn(n+1, t))
}

and wkn_subst(n : int, s : subst) = switch(s) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s', y, arg_names, t) => ConsSubst(wkn_subst(n, s'), y, arg_names, wkn(n+1, t))
}

let wk = wkn(0)
let wk_tele = wkn_tele(0)

let (let*o) (a : Option.t('a), f : 'a => Option.t('b)) : Option.t('b) = switch(a) {
    | None => None 
    | Some(a) => f(a)
}

let rec inv_wkn(n : int, t : tm) : Option.t(tm) = switch(t) {
    | Prop => Some(Prop)
    | Typ => Some(Typ)
    | In(t1, t2) => 
        let*o t1' = inv_wkn(n, t1);
        let*o t2' = inv_wkn(n, t2);
        Some(In(t1', t2'))
    | Arrow(te, t1) =>
        let*o te' = inv_wkn_tele(n+1, te);
        let*o t1' = inv_wkn(n+1, t1);
        Some(Arrow(te', t1'))
    | Ap(Index(x, _), _) when x == n => None
    | Ap(Index(x, y), s1) when x > n => 
        let*o s1' = inv_wkn_subst(n, s1)
        Some(Ap(Index(x-1, y), s1'))
    | Ap(Index(x, y), s1) => 
        let*o s1' = inv_wkn_subst(n, s1)
        Some(Ap(Index(x, y), s1'))
    | Meta(Wkn(n', ms), m) when n == n' => Some(Meta(ms, m))
    | Meta(_) => None
    | Nonsense => Some(Nonsense)
}

and inv_wkn_tele(n : int, te : tele) : Option.t(tele) = switch(te) {
    | EmptyTele => Some(EmptyTele)
    | ConsP(te1, y, p) => 
        let*o te1' = inv_wkn_tele(n, te1);
        let*o p' = inv_wkn(n, p);
        Some(ConsP(te1', y, p'))
    | ConsT(p, te1, y, te2, t) => 
        let*o te1' = inv_wkn_tele(n, te1);
        let*o te2' = inv_wkn_tele(n+1, te2);
        let*o t' = inv_wkn(n+1, t);
        Some(ConsT(p, te1', y, te2', t'))
}

and inv_wkn_subst(n : int, s : subst) : Option.t(subst) = switch(s) {
    | EmptySubst => Some(EmptySubst)
    | ConsSubst(s', y, arg_names, t) => 
        let*o s'' = inv_wkn_subst(n, s');
        let*o t' = inv_wkn(n+1, t);
        Some(ConsSubst(s'', y, arg_names, t'))
}


// let rec sub_shape(s : subst, te : tele) = switch(s, te) {
//     | (Empty, Empty) => true 
//     | (s, ConsP(te', _, _)) => sub_shape(s, te')
//     | (Cons(s', _, te1, _), ConsT(te', _, te2, _)) => sub_shape(s', te') && equiv_tele(te1, te2)
//     | (Empty, _) | (Cons(_), _) => false
// }

let subn_meta_stack(n : int, s : subst, ms : meta_stack) : meta_stack = switch(ms) {
    | Wkn(n', ms') when n == n' => ms'
    | ms => Subn(n, s, ms)
}

// transforms [t] according to the substitution [s] acting on the [n]th index block (the [n]th telescope in the context)
// precondition: [t] is well-formed in a context [c] with [n]th block (telescope) compatible with [s]
let rec subn(n : int, s : subst, t : tm) = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(subn(n, s, t1), subn(n, s, t2))
    | Arrow(te, t1) => 
        let s' = wkn_subst(0, s);
        Arrow(subn_tele(n+1, s', te), subn(n+1, s', t1))
    | Ap(Index(x, y), s1) when x > n => Ap(Index(x-1, y), sub_subst(n, s, s1))
    | Ap(Index(x, y), s1) when x < n => Ap(Index(x, y), sub_subst(n, s, s1))
    | Ap(Index(_n, y), s1) =>
        let s1' = sub_subst(n, s, s1);
        sub_ap(s, y, s1')
    | Meta(ms, m) => Meta(subn_meta_stack(n, s, ms), m)
    | Nonsense => Nonsense
}

// builds a term given by instantiating [s]@[y] with children supplied by [args]
and sub_ap(s : subst, y : int, args : subst) = switch(s, y) {
    | (ConsSubst(_, _, _, t), 0) => sub(args, t)
    | (ConsSubst(s', _, _, _), y) => sub_ap(s', y-1, args)
    | (EmptySubst, _) => failwith("Misaligned sub_ap")
}

and subn_tele(n : int, s : subst, te : tele) = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(subn_tele(n, s, te1), y, subn(n, s, p))
    | ConsT(p, te1, y, te2, t) => 
        let s' = wkn_subst(0, s);
        ConsT(p, subn_tele(n, s, te1), y, subn_tele(n+1, s', te2), subn(n+1, s', t))
}

and sub_subst(n : int, s : subst, s1 : subst) = switch(s1) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s1', y, arg_names, t) => 
        let s' = wkn_subst(0, s);
        ConsSubst(sub_subst(n, s, s1'), y, arg_names, subn(n+1, s', t))
}

and sub(s, t) = subn(0, s, t);
let sub_tele = subn_tele(0)

let rec compatible_args(args , te) : bool = switch(args, te) {
    | (EmptySubstArgs, EmptyTele) => true
    | (args, ConsP(te', _, _)) => compatible_args(args, te')
    | (ConsSubstArgs(args', _, arg_args), ConsT(_, te', _, arg_te, _)) => compatible_args(arg_args, arg_te) && compatible_args(args', te')
    | _ => false
}

type head = 
    | HeadIn 
    | HeadProp 
    | HeadTyp
    | HeadArrow
    | HeadAp

type sort = 
    | SortName
    | SortTerm
    | SortSubstLHS
    | SortTeleLHS
    | SortDemoEntry
    | SortDemo
    | SortProgram

type error = 
    // building
    | Missing(sort)
    | Uninterpretable(sort)
    | Multiple
    | NonVarApHead
    | ProveBlockShape
    // scope
    | FreeVar(name)
    | IndexScope
    | FreeMeta(meta)
    // arity
    | TooFewArgs // an Ap has fewer children than it should
    | TooManyArgs
    | TooFewParams // the LHS of a substitution entry has fewer named parameters than it should
    | TooManyParams
    | MetaStackMisalignment // the substitution stored on a meta is not aligned with its current and original context
    // kernel + elaboration
    | NoGoal
    | CantSkip
    | CantUnskip
    | CantSwap
    | MetaAlreadySolved
    | InvalidRoot(list(error))
    | InvalidClaim(list(error))
    | InvalidSolve(list(error))
    | InvalidTerm(list(error))
    | InvalidInstantiation(list(error))
    | InvalidWeaken
    | EmptyWeaken
    | InconsistentHyp(ctx, tm, tm)
    | InconsistentAp(ctx, tm, tm)
    | InconsistentArrowElimination(ctx, tm, tm)
    | InconsistentFormation(head, ctx, tm)
    | InapplicableFormation(head)
    | FormationNotFormation(head)
    | InapplicableIntroduction(head)
    | IncorrectPremises
    // demo checking
    | GoalsRemain
    | CannotInferProven
    | CannotInferTypeMeta
    | CannotInferTypeNonsense
    | WrongGivens(ctx, tele)
    | InapplicableGiven
    | InapplicableUse
    | CannotCheck(ctx, tm)
    | InapplicableCheck(ctx, tm)
    | UnificationFailure
    | CannotSolve
    // generic
    | S(string);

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
    | ConsT(_, _, z', _, _) when z' == z => Ok(0)
    | ConsT(_, te', _, _, _) => 
        let* i = index_of_name_tele(te', z);
        Ok(i+1)
    | _ => Error(FreeVar(z))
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
    | _ => Error(FreeVar(z))
    }
}

let rec hyp_index_of_name_tele(te : tele, z : name) : result(int, error) = {
    switch(te) {
    | ConsP(_, z', _) when z' == z => Ok(0)
    | ConsP(te', _, _) => 
        let* i = hyp_index_of_name_tele(te', z);
        Ok(i+1)
    | ConsT(_, te', _, _, _) => hyp_index_of_name_tele(te', z)
    | _ => Error(FreeVar(z))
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
    | _ => Error(FreeVar(z))
    }
}

let rec lookup_index_prop_tele(te : tele, y : int) : result(tm, error) = switch(te) {
    | ConsP(_, _, p) when y == 0 => Ok(p)
    | ConsP(te', _, _) when y > 0 => lookup_index_prop_tele(te', y-1)
    | ConsT(_, te', _, _, _) => lookup_index_prop_tele(te', y)
    | _ => Error(IndexScope)
    }

let rec lookup_index_prop(c : ctx, HypIndex(x, y) : hyp_index) : result(tm, error) = {
    switch(c) {
    | Cons(_, te) when x == 0 => lookup_index_prop_tele(te, y)
    | Cons(c', _) when x > 0 => 
        let* p = lookup_index_prop(c', HypIndex(x-1, y));
        Ok(wk(p))
    | _ => Error(IndexScope)
    }
}

let rec lookup_index_term_tele(te : tele, y : int) : result((tele, tm), error) =  switch(te) {
    | ConsT(_, _, _, te, t) when y == 0 => Ok((te, t))
    | ConsT(_, te', _, _, _) when y > 0 => lookup_index_term_tele(te', y-1)
    | ConsP(te', _, _) => lookup_index_term_tele(te', y)
    | _ => Error(IndexScope)
    }

let rec lookup_index_term(c : ctx, Index(x, y) : term_index) : result((tele, tm), error) = {
    switch(c) {
    | Cons(_, te) when x == 0 => lookup_index_term_tele(te, y)
    | Cons(c', _) when x > 0 => 
        let* (te, t) = lookup_index_term(c', Index(x-1, y));
        Ok((wkn_tele(1, te), wkn(1, t)))
    | _ => Error(IndexScope)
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

module MetaMap = Map.Make(Meta);
module MetaSet = Set.Make(Meta);

type metastate = {contexts: MetaMap.t(ctx), count: int}

// precondition: [t] has correct arity in [c]
let rec realize_metas_tm(c : ctx, t : tm, mc : metastate) : (tm, metastate) = switch(t) {
    | Prop => (Prop, mc)
    | Typ => (Typ, mc)
    | In(t1, t2) => 
        let (t1', mc1) = realize_metas_tm(c, t1, mc);
        let (t2', mc2) = realize_metas_tm(c, t2, mc1);
        (In(t1', t2'), mc2)
    | Arrow(te, t1) =>
        let (te', mc1) = realize_metas_tele(Cons(c, te), te, mc);
        let (t1', mc2) = realize_metas_tm(Cons(c, te), t1, mc1);
        (Arrow(te', t1'), mc2)
    | Ap(x, s1) =>
        switch(lookup_index_term(c, x)) {
        | Error(_) => failwith("realize_metas_tm unbound") 
        | Ok((te, _)) => 
            let (s1', mc1) = realize_metas_subst(c, s1, te, mc);
            (Ap(x, s1'), mc1)
        }
    | Meta(ms, Some(m)) => (Meta(ms, Some(m)), mc)
    | Meta(_, None) => 
        let new_meta = Meta.mint(mc.count);
        let mc2 = {contexts: MetaMap.add(new_meta, c, mc.contexts), count: mc.count+1};
        (Meta(Empty, Some(new_meta)), mc2)
    | Nonsense => (Nonsense, mc)
}

and realize_metas_tele(c : ctx, te : tele, mc : metastate) : (tele, metastate) = switch(te) {
    | EmptyTele => (EmptyTele, mc)
    | ConsP(te1, y, p) => 
        let (te1', mc1) = realize_metas_tele(c, te1, mc);
        let (p', mc2) = realize_metas_tm(c, p, mc1);
        (ConsP(te1', y, p'), mc2)
    | ConsT(p, te1, y, te2, t) =>
        let (te1', mc1) = realize_metas_tele(c, te1, mc);
        let (te2', mc2) = realize_metas_tele(Cons(c, te2), te2, mc1);
        let (t', mc3) = realize_metas_tm(Cons(c, te2), t, mc2);
        (ConsT(p, te1', y, te2', t'), mc3)
}

and realize_metas_subst(c : ctx, s : subst, te : tele, mc : metastate) : (subst, metastate) = switch(s, te) {
    | (EmptySubst, EmptyTele) => (EmptySubst, mc)
    | (s, ConsP(te', _, _)) => realize_metas_subst(c, s, te', mc)
    | (ConsSubst(s', y, arg_names, t), ConsT(_, te', _, args_te, _)) => 
        let (s'', mc1) = realize_metas_subst(c, s', te', mc);
        let (t', mc2) = realize_metas_tm(Cons(c, args_te), t, mc1);
        (ConsSubst(s'', y, arg_names, t'), mc2)
    | _ => failwith("realize_metas_subst misaligned")
}

let rec realize_metas_ctx(c : ctx, mc : metastate) : (ctx, metastate) = switch(c) {
    | Empty => (Empty, mc)
    | Cons(c, te) => 
        let (c', mc1) = realize_metas_ctx(c, mc);
        let (te', mc2) = realize_metas_tele(Cons(c, te), te, mc1);
        (Cons(c', te'), mc2)
}

let realize_metas_judgment(J(c, p) : judgment, mc : metastate) : (judgment, metastate) = {
    let (c', mc1) = realize_metas_ctx(c, mc);
    let (p', mc2) = realize_metas_tm(c, p, mc1);
    (J(c', p'), mc2)
}

let rec derealize_metas_tm(t : tm) : tm = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(derealize_metas_tm(t1), derealize_metas_tm(t2))
    | Arrow(te, t1) => Arrow(derealize_metas_tele(te), derealize_metas_tm(t1))
    | Ap(x, s1) => Ap(x, derealize_metas_subst(s1))
    | Meta(_, _) => Meta(Empty, None)
    | Nonsense => Nonsense
}
and derealize_metas_tele(te : tele) : tele = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(derealize_metas_tele(te1), y, derealize_metas_tm(p))
    | ConsT(p, te1, y, te2, t) =>
        ConsT(p, derealize_metas_tele(te1), y, derealize_metas_tele(te2), derealize_metas_tm(t))
}

and derealize_metas_subst(s : subst) = switch(s) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s, z, sa, t) => ConsSubst(derealize_metas_subst(s), z, sa, derealize_metas_tm(t))
}

let rec derealize_metas_ctx(c : ctx) : ctx = switch(c) {
    | Empty => Empty
    | Cons(c, te) => Cons(derealize_metas_ctx(c), derealize_metas_tele(te))
}

let meta_opt_mem(m : Option.t(meta), ms : MetaMap.t(ctx)) : bool = switch(m) {
    | None => true 
    | Some(m) => MetaMap.mem(m, ms)
}

// let rec contains_only_metas(ms : MetaMap.t(ctx), t : tm) : bool = switch(t) {
//     | Prop => true
//     | Typ => true
//     | In(t1, t2) => contains_only_metas(ms, t1) && contains_only_metas(ms, t2)
//     | Arrow(te, t1) => contains_only_metas_tele(ms, te) && contains_only_metas(ms, t1)
//     | Ap(_, s1) => contains_only_metas_subst(ms, s1)
//     | Meta(mstack, m) => contains_only_metas_meta_stack(ms, mstack) && meta_opt_mem(m, ms)
//     | Nonsense => true
// }
// and contains_only_metas_meta_stack(ms : MetaMap.t(ctx), mstack : meta_stack) : bool = switch(mstack) {
//     | Empty => true
//     | Wkn(_, mstack) => contains_only_metas_meta_stack(ms, mstack)
//     | Subn(_, s, mstack) => contains_only_metas_subst(ms, s) && contains_only_metas_meta_stack(ms, mstack)
// }

// and contains_only_metas_tele(ms : MetaMap.t(ctx), te : tele) : bool = switch(te) {
//     | EmptyTele => true 
//     | ConsP(te1, _, p) => contains_only_metas_tele(ms, te1) && contains_only_metas(ms, p)
//     | ConsT(te1, _, te2, t) =>contains_only_metas_tele(ms, te1) && contains_only_metas_tele(ms, te2) && contains_only_metas(ms, t)
// }

// and contains_only_metas_subst(ms : MetaMap.t(ctx), s : subst) : bool = switch(s) {
//     | EmptySubst => true 
//     | ConsSubst(s', _, _, t) => contains_only_metas_subst(ms, s') && contains_only_metas(ms, t)
// }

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
    | ConsT(p, te1, y, te2, t) => ConsT(p, solve_meta_tele(sol, te1), y, solve_meta_tele(sol, te2), solve_meta_tm(sol, t))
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

let solve_meta_tm_list(sol : list((meta, tm)), t : tm) : tm = {
    let f(t, p) = {
        solve_meta_tm(MetaMap.of_list([p]), t)
    };
    List.fold_left(f, t, sol)
}

let solve_meta_tele_list(sol : list((meta, tm)), te : tele) : tele = {
    let f(te, p) = {
        solve_meta_tele(MetaMap.of_list([p]), te)
    };
    List.fold_left(f, te, sol)
}

let solve_meta_subst_list(sol : list((meta, tm)), sub : subst) : subst = {
    let f(sub, p) = {
        solve_meta_subst(MetaMap.of_list([p]), sub)
    };
    List.fold_left(f, sub, sol)
}

let (let**) (f : ('a, list('b)), b : 'a => ('c, list('b))) : ('c, list('b)) = {
    let (a, l1) = f;
    let (c, l2) = b(a);
    (c, l1 @ l2)
}

let rec arity_check_relation_args(te : tele, s : subst_args) : list(error) = switch(te, s) {
    | (EmptyTele, EmptySubstArgs) => [] 
    | (ConsP(te', _, _), s) => arity_check_relation_args(te', s)
    | (ConsT(_, te', _, arg_te, _), ConsSubstArgs(s', _, arg_args)) =>
        arity_check_relation_args(te', s') @ arity_check_relation_args(arg_te, arg_args)
    | (EmptyTele, _) => [TooManyParams]
    | (_, EmptySubstArgs) => [TooFewParams]
}

// precondition: n >= 0
let rec wkn_ctx(n : int, c : ctx) : Option.t(ctx) = switch(c) {
    | Empty => None 
    | Cons(c', _) when n == 0 => Some(c')
    | Cons(c', te) when n > 0 =>
        switch(wkn_ctx(n-1, c')) {
        | None => None 
        | Some(c'') => Some(Cons(c'', te))
        }
    | _ => failwith("invalid argument")
}

// precondition: n >= 0
let rec insertn_ctx(n : int, te : tele, c : ctx) : Option.t(ctx) = switch(c) {
    | c' when n == 0 => Some(Cons(c', te))
    | Cons(c', cte) when n > 0 =>
        switch(insertn_ctx(n-1, te, c')) {
        | None => None 
        | Some(c'') => Some(Cons(c'', cte))
        }
    | Empty => None
    | _ => failwith("invalid argument")
}

let rec arity_equiv_tele(te1 : tele, te2 : tele) : list(error) = switch(te1, te2) {
    | (EmptyTele, EmptyTele) => [] 
    | (ConsP(te1', _, _), te2) => arity_equiv_tele(te1', te2)
    | (te1, ConsP(te2', _, _)) => arity_equiv_tele(te1, te2')
    | (ConsT(_, te1', _, te3, _), ConsT(_, te2', _, te4, _)) => arity_equiv_tele(te3, te4) @ arity_equiv_tele(te1', te2')
    | _ => [MetaStackMisalignment]
}

let rec arity_equiv_ctx(c1 : ctx, c2 : ctx) : list(error) = switch(c1, c2) {
    | (Empty, Empty) => [] 
    | (Cons(c1', te1), Cons(c2', te2)) => arity_equiv_tele(te1, te2) @ arity_equiv_ctx(c1', c2') 
    | _ => [MetaStackMisalignment]
}

let rec tele_of_subst_args(args) = switch(args) {
    | EmptySubstArgs => EmptyTele 
    | ConsSubstArgs(xs, x, xxs) => ConsT(Explicit, tele_of_subst_args(xs), x, tele_of_subst_args(xxs), Nonsense)
};

let rec tele_of_subst(s : subst) = switch(s) {
    | EmptySubst => EmptyTele 
    | ConsSubst(s, z, args, _) => ConsT(Explicit, tele_of_subst(s), z, tele_of_subst_args(args), Nonsense)
};

// checks that each application in [t] is of the correct arity according to [c],
// AND that every meta in [t] appears in [mcs],
// AND that the accumulated substitution on every meta in [t] can apply to the original context of that meta
let rec arity_check(c : ctx, t : tm, mcs : MetaMap.t(ctx)) : list(error) = switch(t) {
    | Prop => []
    | Typ => []
    | In(a1, a2) => arity_check(c, a1, mcs) @ arity_check(c, a2, mcs)
    | Arrow(te, t1) => arity_check_tele(Cons(c, te), te, mcs) @ arity_check(Cons(c, te), t1, mcs)
    | Ap(i, s1) => 
        switch(lookup_index_term(c, i)) {
        | Error(e) => [e] 
        | Ok((te, _)) => arity_check_subst(c, s1, te, mcs)
        }
    | Meta(ms, Some(m)) => switch(MetaMap.find_opt(m, mcs)) {
        | None => [FreeMeta(m)]
        | Some(c_original) => arity_check_stack(c, ms, c_original, mcs)
    }
    | Meta(_, None) => []
    | Nonsense => []
}

and arity_check_tele(c : ctx, te : tele, ms : MetaMap.t(ctx)) : list(error) = switch(te) {
    | EmptyTele => [] 
    | ConsP(te1, _, p) => arity_check_tele(c, te1, ms) @ arity_check(c, p, ms)
    | ConsT(_, te1, _, te2, t) => arity_check_tele(c, te1, ms) @ arity_check_tele(Cons(c, te2), te2, ms) @ arity_check(Cons(c, te2), t, ms)
}

and arity_check_subst(c : ctx, s : subst, te : tele, ms : MetaMap.t(ctx)) : list(error) = switch(s, te) {
    | (EmptySubst, EmptyTele) => [] 
    | (s, ConsP(te', _, _)) => arity_check_subst(c, s, te', ms)
    | (ConsSubst(s', _, args, t), ConsT(_, te', _, args_tele, _)) => 
        arity_check(Cons(c, args_tele), t, ms) @
        arity_check_relation_args(args_tele, args) @
        arity_check_subst(c, s', te', ms)
    | (EmptySubst, _) => [TooFewArgs]
    | (_, EmptyTele) => [TooManyArgs]
}

and arity_check_stack(c : ctx, ms : meta_stack, c_original : ctx, mcs : MetaMap.t(ctx)) : list(error) = switch(ms, c) {
    | (Empty, c) => arity_equiv_ctx(c, c_original)
    | (Wkn(n, ms'), c) => 
        switch(wkn_ctx(n, c)) {
        | None => [MetaStackMisalignment]
        | Some(c') => arity_check_stack(c', ms', c_original, mcs)
        }
    | (Subn(n, s, ms'), c) =>
        let te = tele_of_subst(s);
        switch(arity_check_subst(c, s, te, mcs)) {
        | [] => 
            switch(insertn_ctx(n, te, c)) {
            | None => [MetaStackMisalignment] 
            | Some(c') => arity_check_stack(c', ms', c_original, mcs)
            }
        | es => es
        }
}

let rec arity_check_ctx(c : ctx, ms : MetaMap.t(ctx)) : list(error) = switch(c) {
    | Empty => []
    | Cons(c, te) => arity_check_ctx(c, ms) @ arity_check_tele(Cons(c, te), te, ms)
}

let arity_check_judgment(J(c, t) : judgment, ms : MetaMap.t(ctx)) : list(error) = 
    arity_check_ctx(c, ms) @ arity_check(c, t, ms)
