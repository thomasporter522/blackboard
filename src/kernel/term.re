open Meta 

type meta = Meta.t;

type name = Name(string);

type range = (int, int)

type hyp_index = HypIndex(int, int)
type term_index = Index(int, int)
type term_level = Level(int, int) // first int counts from the root of the context, not the leaf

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
    | SurfaceLevelAp(range, term_level, list(surface_subst_entry))
    | SurfaceMeta(range)
    | SurfaceNonsense;

type subst_args = 
    | EmptySubstArgs 
    | ConsSubstArgs(subst_args, name, subst_args)

and tm = 
    | Prop
    | Typ 
    | In(tm, tm)
    | Arrow(tele, tm)
    | Ap(term_index, subst)
    | Meta(full_subst, meta)
    | Blank
    | Nonsense

and tele = 
    | EmptyTele
    | ConsP(tele, name, tm)
    | ConsT(plicit, tele, name, tele, tm)
    
// substitution for a telescope
and subst =
    | EmptySubst
    | ConsSubst(subst, name, subst_args, tm)

// substitution for a whole context
and full_subst = 
    | EmptyFullSubst
    | ConsFullSubst(full_subst, subst)

type ctx = 
    | Empty 
    | Cons(ctx, tele)

let var(x, y) = Ap(Index(x, y), EmptySubst)


let rec subst_args_of_tele(te : tele) : subst_args = switch(te) {
    | EmptyTele => EmptySubstArgs
    | ConsP(te', _, _) => subst_args_of_tele(te')
    | ConsT(_, te', z, arg_te, _) => 
        let s = subst_args_of_tele(te');
        let arg_s = subst_args_of_tele(arg_te);
        ConsSubstArgs(s, z, arg_s)
}

let rec idxy(te : tele, x : int, y : int) : subst = switch(te) {
    | EmptyTele => EmptySubst 
    | ConsP(te, _, _) => idxy(te, x, y)
    | ConsT(_, te, z, args_te, _) => 
        ConsSubst(idxy(te, x, y+1), z, subst_args_of_tele(args_te), Ap(Index(x+1, y), id_subst(args_te)))
}

and id_subst(te : tele) = idxy(te, 0, 0)

let rec idx(c : ctx, x : int) : full_subst = switch(c) {
    | Empty => EmptyFullSubst 
    | Cons(c, te) => ConsFullSubst(idx(c, x+1), idxy(te, x, 0))
}

let id(c : ctx) : full_subst = idx(c, 0)

let rec tele_length(te : tele) : int = switch(te) {
    | EmptyTele => 0 
    | ConsP(te, _, _)
    | ConsT(_, te, _, _, _) => 1 + tele_length(te)
}

let meta_equiv(m1 : meta, m2 : meta) = Meta.equiv(m1, m2)


let rec equiv(a1 : tm, a2 : tm) : bool = {
    switch(a1, a2) {
    | (Prop, Prop) => true 
    | (Typ, Typ) => true 
    | (In(a1, a2), In(a3, a4)) => equiv(a1, a3) && equiv(a2, a4)
    | (Arrow(a1, a2), Arrow(a3, a4)) => equiv_tele(a1, a3) && equiv(a2, a4)
    | (Ap(a1, a2), Ap(a3, a4)) => a1 == a3 && equiv_subst(a2, a4)
    | (Meta(s1, m1), Meta(s2, m2)) => equiv_full_subst(s1, s2) && meta_equiv(m1, m2)
    | (Blank, Blank) => true
    | (Prop, _) 
    | (Typ, _) 
    | (In(_), _)
    | (Arrow(_), _)
    | (Ap(_), _)
    | (Nonsense, _)
    | (Meta(_), _)
    | (Blank, _) => false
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

and equiv_full_subst(a1 : full_subst, a2 : full_subst) : bool = switch(a1, a2) {
    | (EmptyFullSubst, EmptyFullSubst) => true 
    | (ConsFullSubst(a1, a2), ConsFullSubst(a3, a4)) => equiv_full_subst(a1, a3) && equiv_subst(a2, a4)
    | (EmptyFullSubst, _)
    | (ConsFullSubst(_), _) => false
}

let rec tele_of_subst_args(args) = switch(args) {
    | EmptySubstArgs => EmptyTele 
    | ConsSubstArgs(xs, x, xxs) => ConsT(Explicit, tele_of_subst_args(xs), x, tele_of_subst_args(xxs), Nonsense)
};

let rec tele_of_subst(s : subst) = switch(s) {
    | EmptySubst => EmptyTele 
    | ConsSubst(s, z, args, _) => ConsT(Explicit, tele_of_subst(s), z, tele_of_subst_args(args), Nonsense)
};

let (let*o) (a : Option.t('a), f : 'a => Option.t('b)) : Option.t('b) = switch(a) {
    | None => None 
    | Some(a) => f(a)
}

// let rec inv_wkn(n : int, t : tm) : Option.t(tm) = switch(t) {
//     | Prop => Some(Prop)
//     | Typ => Some(Typ)
//     | In(t1, t2) => 
//         let*o t1' = inv_wkn(n, t1);
//         let*o t2' = inv_wkn(n, t2);
//         Some(In(t1', t2'))
//     | Arrow(te, t1) =>
//         let*o te' = inv_wkn_tele(n+1, te);
//         let*o t1' = inv_wkn(n+1, t1);
//         Some(Arrow(te', t1'))
//     | Ap(Index(x, _), _) when x == n => None
//     | Ap(Index(x, y), s1) when x > n => 
//         let*o s1' = inv_wkn_subst(n, s1)
//         Some(Ap(Index(x-1, y), s1'))
//     | Ap(Index(x, y), s1) => 
//         let*o s1' = inv_wkn_subst(n, s1)
//         Some(Ap(Index(x, y), s1'))
//     | Meta(ms, m) => 
//         let*o ms' = inv_wkn_full_subst(n, ms);
//         Some(Meta(ms', m))
//     | Blank => Some(Blank)
//     | Nonsense => Some(Nonsense)
// }

// and inv_wkn_tele(n : int, te : tele) : Option.t(tele) = switch(te) {
//     | EmptyTele => Some(EmptyTele)
//     | ConsP(te1, y, p) => 
//         let*o te1' = inv_wkn_tele(n, te1);
//         let*o p' = inv_wkn(n, p);
//         Some(ConsP(te1', y, p'))
//     | ConsT(p, te1, y, te2, t) => 
//         let*o te1' = inv_wkn_tele(n, te1);
//         let*o te2' = inv_wkn_tele(n+1, te2);
//         let*o t' = inv_wkn(n+1, t);
//         Some(ConsT(p, te1', y, te2', t'))
// }

// and inv_wkn_subst(n : int, s : subst) : Option.t(subst) = switch(s) {
//     | EmptySubst => Some(EmptySubst)
//     | ConsSubst(s', y, arg_names, t) => 
//         let*o s'' = inv_wkn_subst(n, s');
//         let*o t' = inv_wkn(n+1, t);
//         Some(ConsSubst(s'', y, arg_names, t'))
// }


let rec wkn(n : int, t : tm) = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(wkn(n, t1), wkn(n, t2))
    | Arrow(te, t1) => Arrow(wkn_tele(n+1, te), wkn(n+1, t1))
    | Ap(Index(x, y), s1) when x >= n => Ap(Index(x+1, y), wkn_subst(n, s1))
    | Ap(Index(x, y), s1) => Ap(Index(x, y), wkn_subst(n, s1))
    | Meta(ms, m) => Meta(wkn_full_subst(n, ms), m)
    | Blank => Blank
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

and wkn_full_subst(n : int, fs : full_subst) = switch(fs) {
    | EmptyFullSubst => EmptyFullSubst 
    | ConsFullSubst(fs, s) => ConsFullSubst(wkn_full_subst(n, fs), wkn_subst(n, s))
}

let wk = wkn(0)
let wk_tele = wkn_tele(0)

// transforms [t] according to the substitution [s] acting on the [n]th index block (the [n]th telescope in the context)
// precondition: [t] is well-formed in a context [c] with [n]th block (telescope) compatible with [s]
let rec subn(n : int, s : subst, t : tm) = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(subn(n, s, t1), subn(n, s, t2))
    | Arrow(te, t1) => 
        let s' = wkn_subst(0, s);
        Arrow(subn_tele(n+1, s', te), subn(n+1, s', t1))
    | Ap(Index(x, y), s1) when x > n => Ap(Index(x-1, y), subn_subst(n, s, s1))
    | Ap(Index(x, y), s1) when x < n => Ap(Index(x, y), subn_subst(n, s, s1))
    | Ap(Index(_n, y), s1) =>
        let s1' = subn_subst(n, s, s1);
        sub_ap(s, y, s1')
    | Meta(fs, m) => Meta(subn_full_subst(n, s, fs), m)
    | Blank => Blank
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

and subn_subst(n : int, s : subst, s1 : subst) = switch(s1) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s1', y, arg_names, t) => 
        let s' = wkn_subst(0, s);
        ConsSubst(subn_subst(n, s, s1'), y, arg_names, subn(n+1, s', t))
}

and subn_full_subst(n : int, s : subst, fs : full_subst) = switch(fs) {
    | EmptyFullSubst => EmptyFullSubst 
    | ConsFullSubst(fs, s') => ConsFullSubst(subn_full_subst(n, s, fs), subn_subst(n, s, s'))
}

and sub(s, t) = subn(0, s, t);
let sub_tele = subn_tele(0)

let rec full_sub(s : full_subst, t : tm) = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(full_sub(s, t1), full_sub(s, t2))
    | Arrow(te, t1) => 
        let s' = ConsFullSubst(wkn_full_subst(0, s), id_subst(te));
        Arrow(full_sub_tele(s', te), full_sub(s', t1))
    | Ap(Index(x, y), s1) =>
        let s1' = full_sub_subst(s, s1);
        full_sub_ap(s, x, y, s1')
    | Meta(fs, m) => Meta(full_sub_full_subst(s, fs), m)
    | Blank => Blank
    | Nonsense => Nonsense
}

and full_sub_ap(s : full_subst, x : int, y : int, args : subst) = switch(s, x) {
    | (ConsFullSubst(_, s), 0) => sub_ap(s, y, args)
    | (ConsFullSubst(s', _), _) => full_sub_ap(s', x-1, y, args)
    | (EmptyFullSubst, _) => failwith("Misaligned full_sub_ap")
}

and full_sub_tele(s : full_subst, te : tele) = switch(te) {
    | EmptyTele => EmptyTele 
    | ConsP(te1, y, p) => ConsP(full_sub_tele(s, te1), y, full_sub(s, p))
    | ConsT(p, te1, y, te2, t) => 
        let s' = ConsFullSubst(wkn_full_subst(0, s), id_subst(te2));
        ConsT(p, full_sub_tele(s, te1), y, full_sub_tele(s', te2), full_sub(s', t))
}

and full_sub_subst(s : full_subst, s1 : subst) = switch(s1) {
    | EmptySubst => EmptySubst 
    | ConsSubst(s1', y, arg_names, t) => 
        let s' = ConsFullSubst(wkn_full_subst(0, s), id_subst(tele_of_subst_args(arg_names)));
        ConsSubst(full_sub_subst(s, s1'), y, arg_names, full_sub(s', t))
}

and full_sub_full_subst(s : full_subst, fs : full_subst) = switch(fs) {
    | EmptyFullSubst => EmptyFullSubst 
    | ConsFullSubst(fs, s') => ConsFullSubst(full_sub_full_subst(s, fs), full_sub_subst(s, s'))
}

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
    | MoreThanZeroArgs // too many args, when there should be zero args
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

let rec length_of_ctx(c) = switch(c) {
    | Empty => 0 
    | Cons(c, _) => 1 + length_of_ctx(c)
}


// removes the beginning of c2 of the same size as c1
let rec trim_ctx(c1 : list(string), c2 : list(string)) : list(string) = switch(c1, c2) {
    | ([], c2) => c2
    | (_, []) => []
    | ([_, ...t1], [_, ...t2]) => trim_ctx(t1, t2)
}

let rec lookup_level_term(~c_length : option(int) = None, c : ctx, Level(x, y) : term_level) : result((tele, tm, term_index), error) = {
    switch(c_length) {
    | None => 
        let c_length = length_of_ctx(c);
        lookup_level_term(~c_length = Some(c_length), c, Level(x, y));
    | Some(c_length) => 
        switch(c) {
        | Cons(_, te) when x+1 == c_length => {
            let* (te, t) = lookup_index_term_tele(te, y);
            Ok((te, t, Index(0, y)))
        }
        | Cons(c', _) when x+1 < c_length => 
            let* (te, t, Index(x, y)) = lookup_level_term(~c_length = Some(c_length - 1), c', Level(x, y));
            Ok((wkn_tele(1, te), wkn(1, t), Index(x+1, y)))
        | _ => Error(IndexScope)
        }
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
    | Meta(ms, m) => (Meta(ms, m), mc)
    | Blank => 
        let new_meta = Meta.mint(mc.count);
        let mc2 = {contexts: MetaMap.add(new_meta, c, mc.contexts), count: mc.count+1};
        (Meta(id(c), new_meta), mc2)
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
    | Meta(_, _) => Blank
    | Blank => Blank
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

let rec solve_meta_meta(sol : MetaMap.t(tm), fs : full_subst, m : meta) : tm =  {
    let fs' = solve_meta_full_subst(sol, fs);
    switch(MetaMap.find_opt(m, sol)) {
    | None => Meta(fs', m)
    | Some(t) => full_sub(fs', t)
    }
}

and solve_meta_tm(sol : MetaMap.t(tm), t : tm) : tm = switch(t) {
    | Prop => Prop
    | Typ => Typ
    | In(t1, t2) => In(solve_meta_tm(sol, t1), solve_meta_tm(sol, t2))
    | Arrow(te, t1) => Arrow(solve_meta_tele(sol, te), solve_meta_tm(sol, t1))
    | Ap(Index(x, y), s1) => Ap(Index(x, y), solve_meta_subst(sol, s1))
    | Meta(ms, m)  => solve_meta_meta(sol, ms, m)
    | Blank => Blank
    | Nonsense => Nonsense
}

and solve_meta_full_subst(sol : MetaMap.t(tm), ms : full_subst) : full_subst = switch(ms) {
    | EmptyFullSubst => EmptyFullSubst
    | ConsFullSubst(ms, s) => ConsFullSubst(solve_meta_full_subst(sol, ms), solve_meta_subst(sol, s))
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
    | Meta(fs, m) => switch(MetaMap.find_opt(m, mcs)) {
        | None => [FreeMeta(m)]
        | Some(c_original) => arity_check_full_subst(c, fs, c_original, mcs)
    }
    | Blank => []
    | Nonsense => []
}

and arity_check_tele(c : ctx, te : tele, ms : MetaMap.t(ctx)) : list(error) = switch(te) {
    | EmptyTele => [] 
    | ConsP(te1, _, p) => arity_check_tele(c, te1, ms) @ arity_check(c, p, ms)
    | ConsT(_, te1, _, te2, t) => arity_check_tele(c, te1, ms) @ arity_check_tele(Cons(c, te2), te2, ms) @ arity_check(Cons(c, te2), t, ms)
}

and arity_check_subst(~root : bool = true, c : ctx, s : subst, te : tele, ms : MetaMap.t(ctx)) : list(error) = switch(s, te) {
    | (EmptySubst, EmptyTele) => [] 
    | (s, ConsP(te', _, _)) => arity_check_subst(~root = false, c, s, te', ms)
    | (ConsSubst(s', _, args, t), ConsT(_, te', _, args_tele, _)) => 
        arity_check(Cons(c, args_tele), t, ms) @
        arity_check_relation_args(args_tele, args) @
        arity_check_subst(~root = false, c, s', te', ms)
    | (EmptySubst, _) => [TooFewArgs]
    | (_, EmptyTele) => [root ? MoreThanZeroArgs : TooManyArgs]
}

and arity_check_full_subst(c : ctx, fs : full_subst, c_original : ctx, mcs : MetaMap.t(ctx)) : list(error) = switch(fs, c_original) {
    | (EmptyFullSubst, Empty) => [] 
    | (ConsFullSubst(fs', s), Cons(c', te)) => 
        arity_check_subst(c, s, te, mcs) @
        arity_check_full_subst(c, fs', c', mcs)
    | (EmptyFullSubst, _) => [TooFewArgs]
    | (_, Empty) => [TooManyArgs]
}

let rec arity_check_ctx(c : ctx, ms : MetaMap.t(ctx)) : list(error) = switch(c) {
    | Empty => []
    | Cons(c, te) => arity_check_ctx(c, ms) @ arity_check_tele(Cons(c, te), te, ms)
}

let arity_check_judgment(J(c, t) : judgment, ms : MetaMap.t(ctx)) : list(error) = 
    arity_check_ctx(c, ms) @ arity_check(c, t, ms)
