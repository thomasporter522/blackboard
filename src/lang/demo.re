open Kernel.Term
open Kernel.Deriv.PartialDerivation
open Kernel.Deriv
// open Kernel.Print
open Elab

let probe(s: t) = print_endline("CTX:\n" ++ string_of_goal_ctx(s) ++ "\nGOAL:\n" ++ string_of_goal_type(s));
let probes(s: t) = print_endline("CTX:\n" ++ string_of_goal_ctx(s) ++ "\nGOAL:\n" ++ string_of_goal_types(s));

type schema = 
    | Definition

type tactic = 
    | Check
    | Direct
    | Witness(surface_tm)
    | GivenAll
    | Schema(schema)

type primitive = 
    | Hyp(name)
    | ElabHyp(hyp_index)
    | InFrom(surface_tm, demo, demo)
    | ElabInFrom(tm)
    | PropForm
    | TypForm
    | ArrowForm(list(demo))
    | ArrowIntro(demo)
    | ArrowElim(list(surface_tele_entry), surface_tm, list(surface_subst_entry), list(demo))
    | ElabArrowElim(tele, tm, subst, list(demo))
    | ApForm(list(demo))

and surface_demo_tele = 
    | EmptySurfaceDemoTele
    | ConsSurfaceDemoP(surface_demo_tele, name, surface_tm, demo)
    | ConsSurfaceDemoT(plicit, surface_demo_tele, name, surface_demo_tele, surface_tm, demo)

// surface version of a demo_subst, which is
// a substitution (assignment of names to term telescope entries, possibly with arguments)
// WITH demos proving the proposition telescope entries
and surface_demo_subst = 
    | EmptySurfaceDemoSubst
    | ConsSurfaceDemoD(surface_demo_subst, demo)
    | ConsSurfaceDemoS(range, surface_demo_subst, name, surface_subst_args, surface_tm)

and demo = 
    | Hole(range)
    | Primitive(range, primitive)
    | Given(range, surface_demo_tele, demo)
    | Seq(demo, demo)
    | Claim(range, name, surface_tm, demo, demo)
    | Suffices(range, name, surface_tm, demo, demo)
    | Obvious(range)
    | Use(range, demo, surface_demo_subst)
    | UseImplicit(range, demo)
    | Tactic(range, tactic, list(demo))
    | Nonsense(range)

and tm_or_demo = 
    | Tm(surface_tm)
    | Demo(demo)

type demo_tele = 
    | EmptyDemoTele
    | ConsDemoP(demo_tele, name, tm, demo)
    | ConsDemoT(plicit, demo_tele, name, demo_tele, tm, demo)

let seq(d1, d2) = Seq(d1, d2);

let seqs(ds) = switch(ds) {
    | [] => failwith("empty seqs")
    | [d, ...ds'] => List.fold_left(seq, d, ds')
}

type report = {
    open_goals : list((judgment, (int, int))),
    meta_solutions : list((ctx, tm, (int, int))),
    errors : list(ranged_error),
    completes : list((int, int))
}

let mk_report (open_goals : list((judgment, (int, int))), errors : list(ranged_error)) : report = {
    open_goals, errors, meta_solutions: [], completes: []
}

let pure_report : report = mk_report([], [])

let merge_reports(r1 : report, r2 : report) : report = {
    open_goals : r1.open_goals @ r2.open_goals,
    meta_solutions : r1.meta_solutions @ r2.meta_solutions,
    errors : r1.errors @ r2.errors,
    completes: r1.completes @ r2.completes,
}

let rec merge_report_list(rs : list(report)) : report = switch(rs){
    | [] => pure_report
    | [h, ...t] => merge_reports(h, merge_report_list(t))
}

type demo_result = (t, report)

let skip_and_errors(s : t, es) : (t, report) {
    let s' = Result.get_ok(skip(s));
    (s', mk_report([], es))
}

let skip_and_error(s : t, e : ranged_error) = skip_and_errors(s, [e])

let skip_and_no_error(s : t) : (t, report) {
    let s' = Result.get_ok(skip(s));
    (s', pure_report)
}

let pure(s : t, x : result(t, error), range : (int, int)) : demo_result = switch(x) {
    | Ok(s') => (s', pure_report)
    | Error(e) => skip_and_error(s, err(e, range))
}

type check_state = {s : t, subgoals : int, despair : int}

type check_result = (check_state, report)

// let (let-?) = (x: demo_result, f: list(ranged_error) => demo_result): demo_result =>
//   if(snd(x).errors == []) { x } else { f(snd(x).errors) }

let (let-+) = (x: demo_result, f: t => demo_result): demo_result =>
  if(snd(x).errors == []) { f(fst(x)) } else { x }

let (let-*) = ((a, r1): ('a, report), f: 'a => ('b, report)): ('b, report) => {
  let (b, r2) = f(a);
  (b, merge_reports(r1, r2))
}

let (let-&) = (x : (t, result('a, ranged_error)), f : 'a => demo_result) : demo_result => {
    switch(snd(x)) {
    | Ok(a) => f(a)
    | Error(e) => skip_and_error(fst(x), e)
    }
}

let skip_and_errors_check(st : check_state, es) : check_result {
    let s = Result.get_ok(skip(st.s));
    ({s, subgoals: st.subgoals - 1, despair : 0}, mk_report([], es))
}

let skip_and_error_check(s : check_state, e : ranged_error) = skip_and_errors_check(s, [e])

let (let--&) = ((st, re) : (check_state, result('a, ranged_error)), f : 'a => check_result) : check_result => {
    switch(re) {
    | Ok(a) => f(a)
    | Error(e) =>
        let s = Result.get_ok(skip(st.s));
        ({s, subgoals : st.subgoals - 1, despair : 0}, mk_report([], [e]))
    }
}

let (let---&) = ((st, re) : (check_state, result(t, ranged_error)), f : check_state => check_result) : check_result => {
    switch(re) {
    | Ok(s) => f({...st, s})
    | Error(e) =>
        let s = Result.get_ok(skip(st.s));
        ({s, subgoals : st.subgoals - 1, despair : 0}, mk_report([], [e]))
    }
}


let (let-**) = ((x, es) : ('a, list(ranged_error)), f: 'a => demo_result): demo_result => {
  let (t, r) = f(x);
  (t, {...r, errors : r.errors @ es})
}

let rec range_of_demo(d : _) : range = switch(d) {
    | Hole(r)
    | Primitive(r, _)
    | Given(r, _, _)
    | Claim(r, _, _, _, _)
    | Suffices(r, _, _, _, _)
    | Use(r, _, _)
    | UseImplicit(r, _)
    | Obvious(r)
    | Tactic(r, _, _)
    | Nonsense(r)  => r
    | Seq(d1, d2) => 
        let (a, _) = range_of_demo(d1);
        let (_, b) = range_of_demo(d2);
        (a, b)
}

let rec split_demo_tele(c : ctx, dte : demo_tele) : (tele, list(demo)) = switch(dte) {
    | EmptyDemoTele => (EmptyTele, [])
    | ConsDemoP(dte', z, p, d) => 
        let (te', ds) = split_demo_tele(c, dte');
        (ConsP(te', z, p), ds @ [d])
    | ConsDemoT(p, dte', z, args, t, d) => 
        let (te', ds1) = split_demo_tele(c, dte');
        let (args', ds2) = split_demo_tele(c, args);
        (ConsT(p, te', z, args', t), ds1 @ ds2 @ [d])
};

let rec split_demo_subst(r : range, c : ctx, te : tele, dsub : surface_demo_subst) : (Option.t((subst, list(demo))), list(ranged_error)) = {
    switch(te, dsub) {
    | (EmptyTele, EmptySurfaceDemoSubst) => (Some((EmptySubst, [])), [])
    | (ConsP(te', _, _), ConsSurfaceDemoD(dsub', d)) => 
        let** rc = split_demo_subst(r, c, te', dsub');
        let split = {
            let*o (sub, ds) = rc;
            Some((sub, ds @ [d]))
        };
        (split, [])
    | (ConsT(Implicit, te', _, args_te, _), dsub) => 
        let** rc = split_demo_subst(r, c, te', dsub);
        let split = {
            let*o (sub, ds) = rc;
            Some((ConsSubst(sub, Name("_"), subst_args_of_tele(args_te), Blank), ds @ [Obvious(r)]))
        };
        (split, [])
    | (ConsT(Explicit, te', _, args_te, _), ConsSurfaceDemoS(r, dsub', z, sargs, p)) =>
        let** rc = split_demo_subst(r, c, te', dsub');
        switch(rename_tele_with_subst_args(args_te, sargs)) {
        | Error(e) => (None, [err(e, r)])
        | Ok((args_te', args)) => 
            let** p' = Elab.tm_of_surface(Cons(c, args_te'), p);
            let split = {
                let*o (sub, ds) = rc;
                Some((ConsSubst(sub, z, args, p'), ds @ [Obvious(r)]))
            };
            (split, [])
        }
    | _ => (None, [err(TooFewArgs, r)])
    }
};

let rec default_demo_subst(r : range, te : tele) : ((subst, list(demo)), list(ranged_error)) = {
    switch(te) {
    | EmptyTele => ((EmptySubst, []), [])
    | ConsP(te', _, _) => 
        let** (sub, ds) = default_demo_subst(r, te');
        ((sub, ds @ [Obvious(r)]), [])
    | ConsT(_, te', _, args_te, _) => 
        let** (sub, ds) = default_demo_subst(r, te');
        ((ConsSubst(sub, Name("_"), subst_args_of_tele(args_te), Blank), ds @ [Obvious(r)]), [])
    }
};

let rec names_of_demo_tele(dte : surface_demo_tele) : tele = switch(dte) {
| EmptySurfaceDemoTele => EmptyTele
| ConsSurfaceDemoP(dte', z, _, _) => ConsP(names_of_demo_tele(dte'), z, Nonsense)
| ConsSurfaceDemoT(p, dte', z, args, _, _) => ConsT(p, names_of_demo_tele(dte'), z, names_of_demo_tele(args), Nonsense)
};

let rec demo_tele_of_surface(c : ctx, dte : surface_demo_tele) : (demo_tele, list(ranged_error)) = switch(dte) {
    | EmptySurfaceDemoTele => (EmptyDemoTele, [])
    | ConsSurfaceDemoP(dte, z, p, d) => 
        let** p' = Elab.tm_of_surface(c, p);
        let** dte' = demo_tele_of_surface(c, dte);
        (ConsDemoP(dte', z, p', d), [])
    | ConsSurfaceDemoT(p, dte, z, args, t, d) =>
        let** dte' = demo_tele_of_surface(c, dte);
        let** args' = demo_tele_of_surface(Cons(c, names_of_demo_tele(args)), args);
        let (args'', _) = split_demo_tele(c, args');
        let** t' = Elab.tm_of_surface(Cons(c, args''), t);
        (ConsDemoT(p, dte', z, args', t', d), [])
};

let contained_demo_tele_of_surface(c, dte) = demo_tele_of_surface(Cons(c, names_of_demo_tele(dte)), dte);

let rec infer_proven_primitive(c : ctx, r : range, p : primitive) : result(tm, ranged_error) = switch(p) {
    | Hyp(z) => 
        let* i = arrange(hyp_index_of_name(c, z), r);
        infer_proven_primitive(c, r, ElabHyp(i))
    | ElabHyp(i) => arrange(lookup_index_prop(c, i), r)
    | _ => Error(err(CannotInferProven, r))
}


let rec entirely_implicit(te : tele) : bool = switch(te) {
    | EmptyTele => true 
    | ConsP(_) => false
    | ConsT(Implicit, te, _, _, _) => entirely_implicit(te)
    | ConsT(Explicit, _, _, _, _) => false
};  

// infers the type proven by a demo in a context
let rec infer_proven(s : t, c : ctx, d : demo) : result((t, tm), ranged_error) = {
    let idk = Error(err(CannotInferProven, range_of_demo(d)));
    let astate(s, r) = switch(r) {
    | Ok(a) => Ok((s, a))
    | Error(e) => Error(e)
    };
    switch(d) {
    | Primitive(r, p) => astate(s, infer_proven_primitive(c, r, p))
    | Use(r, d, dsub) => 
        let* (s, used_statement) = infer_proven(s, c, d);
        switch(used_statement) {
        | Arrow(te, _) when entirely_implicit(te) => infer_proven(s, c, Use(r, UseImplicit(r, d), dsub))
        | Arrow(te, p) => 
            switch(split_demo_subst(r, c, te, dsub)) {
            | (Some((su, _)), _) => Ok((s, sub(su, p)))
            | (None, _) => idk
            }
        | _ => idk
        }
    | UseImplicit(r, d) => 
        let* (s, used_statement) = infer_proven(s, c, d);
        switch(used_statement) {
        | Arrow(te, p) => 
            let ((su, _), _) = default_demo_subst(r, te);
            let (s, su) = realize_subst(s, c, su, te);
            Ok((s, sub(su, p)))
        | _ => idk
        }
    | _ => idk
    }
}

// infers the type of a term in a context
let rec infer_typ(c : ctx, a : tm) : result(tm, error) = switch(a) {
    | Prop => Ok(Typ)
    | Typ => Ok(Typ)
    | In(_) => Ok(Prop)
    | Arrow(te, t) =>
        let* i = infer_typ(Cons(c, te), t);
        Ok(i)
    | Ap(x, su) =>
        let* (_, t) = lookup_index_term(c, x);
        Ok(sub(su, t))
    | Meta(_)
    | Blank => Error(CannotInferTypeMeta)
    | Nonsense => Error(CannotInferTypeNonsense)
}

type unification_result = 
    | Success(list((meta, tm)))
    | Failure

let add_solution(sol1, re) = switch(re) {
    | Failure => Failure 
    | Success(sol2) => Success(sol1 @ sol2)
}


// this is totally wrong
let rec inv_full_sub(n : int, s : full_subst, t : tm) : Option.t(tm) = switch(t) {
    | Prop => Some(Prop)
    | Typ => Some(Typ)
    | In(t1, t2) => 
        let*o t1' = inv_full_sub(n, s, t1);
        let*o t2' = inv_full_sub(n, s, t2);
        Some(In(t1', t2'))
    | Arrow(te, t1) => 
        let s' = ConsFullSubst(wkn_full_subst(0, s), id_subst(te));
        let*o te' = inv_full_sub_tele(n+1, s', te);
        let*o t1' = inv_full_sub(n+1, s', t1);
        Some(Arrow(te', t1'))
    | Ap(Index(x, y), s1) =>
        let*o s1' = inv_full_sub_subst(n, s, s1);
        let*o i = inv_full_sub_ap(s, x, y);
        Some(Ap(i, s1'))
    | Meta(fs, m) => 
        let*o fs' = inv_full_sub_full_subst(n, s, fs);
        Some(Meta(fs', m))
    | Blank => Some(Blank)
    | Nonsense => Some(Nonsense)
}

and inv_sub_ap(s : subst, x : int, y : int) = switch(s) {
    | ConsSubst(_, _, sargs, Ap(Index(x', y'), args')) 
        when x' == x+1 && y' == y && args' == id_subst(tele_of_subst_args(sargs)) => 
        Some(Index(0, 0))
    | ConsSubst(s, _, _, _) => 
        let*o Index(x, y) = inv_sub_ap(s, x, y);
        Some(Index(x, y+1))
    | EmptySubst => None
}

and inv_full_sub_ap(s : full_subst, x : int, y : int) : Option.t(term_index) = switch(s) {
    | ConsFullSubst(fs, s) => switch(inv_sub_ap(s, x, y)) {
        | None => 
            let*o Index(x', y') = inv_full_sub_ap(fs, x, y);
            Some(Index(x'+1, y'))
        | Some(i) => Some(i)
    }
    | EmptyFullSubst => None
}

and inv_full_sub_tele(n : int, s : full_subst, te : tele) : Option.t(tele) = switch(te) {
    | EmptyTele => Some(EmptyTele)
    | ConsP(te1, y, p) => 
        let*o te1' = inv_full_sub_tele(n, s, te1);
        let*o p' = inv_full_sub(n, s, p);
        Some(ConsP(te1', y, p'))
    | ConsT(p, te1, y, te2, t) => 
        let*o te1' = inv_full_sub_tele(n, s, te1);
        let s' = ConsFullSubst(wkn_full_subst(0, s), id_subst(te2));
        let*o te2' = inv_full_sub_tele(n+1, s', te2);
        let*o t' = inv_full_sub(n, s', t);
        Some(ConsT(p, te1', y, te2', t'))
}

and inv_full_sub_subst(n : int, s : full_subst, s1 : subst) : Option.t(subst) = switch(s1) {
    | EmptySubst => Some(EmptySubst)
    | ConsSubst(s1, y, arg_names, t) => 
        let*o s1' = inv_full_sub_subst(n, s, s1);
        let s' = ConsFullSubst(wkn_full_subst(0, s), id_subst(tele_of_subst_args(arg_names)));
        let*o t' = inv_full_sub(n+1, s', t);
        Some(ConsSubst(s1', y, arg_names, t'))
}

and inv_full_sub_full_subst(n : int, s : full_subst, fs : full_subst) : Option.t(full_subst) = switch(fs) {
    | EmptyFullSubst => Some(EmptyFullSubst)
    | ConsFullSubst(fs, s') => 
        let*o fs' = inv_full_sub_full_subst(n, s, fs);
        let*o s'' = inv_full_sub_subst(n, s, s');
        Some(ConsFullSubst(fs', s''))
}

let solve_meta_with_full_subst(fs : full_subst, m : meta, t : tm) : unification_result = 
    switch(inv_full_sub(0, fs, t)) {
    | None => Failure 
    | Some(t') => Success([(m, t')])
    }

let rec unify(t1 : tm, t2 : tm) : unification_result = switch(t1, t2) {
    | (Blank, _)
    | (_, Blank) => failwith("cannot unifiy unrealized terms")
    | (Meta(fs1, m1), Meta(fs2, m2)) when meta_equiv(m1, m2) => equiv_full_subst(fs1, fs2) ? Success([]) : Failure
    | (Meta(ms1, m1), Meta(ms2, m2)) => 
        switch(solve_meta_with_full_subst(ms1, m1, Meta(ms2, m2))) {
        | Success(sol) => Success(sol)
        | Failure => solve_meta_with_full_subst(ms2, m2, Meta(ms1, m1))
        }
    | (Meta(ms, m), t)
    | (t, Meta(ms, m)) => solve_meta_with_full_subst(ms, m, t)
    | (Prop, Prop)
    | (Typ, Typ) => Success([])  
    | (In(t1, t2), In(t3, t4)) =>
        switch(unify(t1, t3)) {
        | Failure => Failure
        | Success(sol) =>
            let t2' = solve_meta_tm_list(sol, t2);
            let t4' = solve_meta_tm_list(sol, t4);
            add_solution(sol, unify(t2', t4'))
        } 
    | (Arrow(te1, t1), Arrow(te2, t2)) => 
        switch(unify_tele(te1, te2)) {
        | Failure => Failure
        | Success(sol) =>
            let t1' = solve_meta_tm_list(sol, t1);
            let t2' = solve_meta_tm_list(sol, t2);
            add_solution(sol, unify(t1', t2'))
        } 
    | (Ap(x1, su1), Ap(x2, su2)) when x1 == x2 => 
        unify_subst(su1, su2)
    | _ => Failure
}

and unify_tele(te1 : tele, te2 : tele) : unification_result = switch(te1, te2) {
    | (EmptyTele, EmptyTele) => Success([])
    | (ConsP(te1, _, t1), ConsP(te2, _, t2)) => 
        switch(unify_tele(te1, te2)) {
        | Failure => Failure
        | Success(sol) =>
            let t1' = solve_meta_tm_list(sol, t1);
            let t2' = solve_meta_tm_list(sol, t2);
            add_solution(sol, unify(t1', t2'))
        } 
    | (ConsT(p1, te1, _, te2, t1), ConsT(p2, te3, _, te4, t2)) when p1 == p2 => 
        switch(unify_tele(te1, te3)) {
        | Failure => Failure
        | Success(sol1) =>
            let te2' = solve_meta_tele_list(sol1, te2);
            let te4' = solve_meta_tele_list(sol1, te4);
            switch(unify_tele(te2', te4')) {
            | Failure => Failure
            | Success(sol2) =>
                let t1' = solve_meta_tm_list(sol1, t1);
                let t2' = solve_meta_tm_list(sol1, t2);
                let t1'' = solve_meta_tm_list(sol2, t1');
                let t2'' = solve_meta_tm_list(sol2, t2');
                add_solution(sol1, add_solution(sol2, unify(t1'', t2'')))
            } 
        } 
    | _ => Failure
}

and unify_subst(su1 : subst, su2 : subst) : unification_result = switch(su1, su2) {
    | (EmptySubst, EmptySubst) => Success([])
    | (ConsSubst(su1, _, args1, t1), ConsSubst(su2, _, args2, t2)) when equiv_subst_arg(args1, args2) => 
        switch(unify_subst(su1, su2)) {
        | Failure => Failure
        | Success(sol) =>
            let t1' = solve_meta_tm_list(sol, t1);
            let t2' = solve_meta_tm_list(sol, t2);
            add_solution(sol, unify(t1', t2'))
        }
    | _ => Failure
}

let rec check_primitive(s, r, p) = switch(p) {
    | ArrowIntro(d) => 
        let-& s = (s, arrange(arrow_introduction(s), r));
        check_demo(s, d)
    | Hyp(z) =>
        let-& i = (s, arrange(hyp_index_of_name(goal_ctx(s), z), r));
        check_primitive(s, r, ElabHyp(i));
    | ElabHyp(i) => {
        let (c, p) = goal_tuple(s);
        let-& found = (s, arrange(lookup_index_prop(c, i), r));
        switch(unify(found, p)) {
            | Success(sol) => {
                let-& s = (s, arrange(solve_metas(s, sol), r));
                pure(s, hyp(s, i), r);
            }
            | Failure => skip_and_error(s, err(InconsistentHyp(c, found, p), r)) 
        }
    }
    | ArrowForm(ds) => 
        let-& s = (s, arrange(arrow_formation(s), r));
        check_demos(s, ds)
    | _ => failwith("todo: more check_primitive cases")
}


// returns a telescope made from the names of [te1] and the types from [te2]
and rename_tele(te1 : tele, te2 : tele) : tele= switch(te1, te2) {
    | (EmptyTele, EmptyTele) => EmptyTele
    | (ConsP(te1', z, _), ConsP(te2', _, p)) => 
        ConsP(rename_tele(te1', te2'), z, p)
    | (ConsT(p1, te1', z, args_te1, _), ConsT(p2, te2', _, args_te2, t)) when p1 == p2 => 
        ConsT(p1, rename_tele(te1', te2'), z, rename_tele(args_te1, args_te2), t)
    | _ => failwith("rename_tele misalignment")
}

and given(s : t, r, dte : surface_demo_tele, d) : demo_result = {
    let (c, goal) = goal_tuple(s);
    let-** dte' = contained_demo_tele_of_surface(c, dte);
    switch(goal) {
    | Arrow(te, _) => {
        let (te', ds) = split_demo_tele(c, dte');
        let (s, te'') = realize_tele(s, Cons(c, te'), te');
        switch(unify_tele(te, te'')) {
            | Success(sol) => {
                let-& s = (s, arrange(solve_metas(s, sol), r));
                switch(goal_prop(s)) {
                | Arrow(te, _) =>
                    let te_intro = rename_tele(te'', te);
                    let-& s = (s, arrange(arrow_introduction(~te' = Some(te_intro), s), r));
                    check_demo(s, seqs(ds @ [d]))
                | _ => failwith("impossible")
                }
            }
            | Failure =>  skip_and_error(s, err(WrongGivens(c, te), r)) 
        }
    }
    | _ => skip_and_error(s, err(InapplicableGiven, r))
    }
}

and use(s : t, r : range, d : demo, dsub: surface_demo_subst) : demo_result = {
    let (c, _) = goal_tuple(s);
    let-& (s, used_statement) = (s, infer_proven(s, c, d));
    let (s, used_statement) = realize(s, c, used_statement);
    use_with_statement(s, r, d, used_statement, dsub)
}

and use_with_statement(s : t, r : range, d : demo, used_statement : tm, dsub: surface_demo_subst) : demo_result = {
    let (c, goal) = goal_tuple(s);
    switch(used_statement) {
    | Arrow(te, conclusion) when entirely_implicit(te) =>
        let-** (su, _) = default_demo_subst(r, te); 
        let (s, su) = realize_subst(s, c, su, te);
        let new_statement = sub(su, conclusion);
        use_with_statement(s, r, UseImplicit(r, d), new_statement, dsub)
    | Arrow(te, p) =>
        let-** split = split_demo_subst(r, c, te, dsub);
        switch(split) {
        | None => skip_and_no_error(s)
        | Some((sub', ds)) => {
            let (s, sub') = realize_subst(s, c, sub', te);
            switch(unify(goal, sub(sub', p))) {
                | Success(sol) => {
                    let-& s = (s, arrange(solve_metas(s, sol), r));
                    let te = solve_meta_tele_list(sol, te);
                    let p = solve_meta_tm_list(sol, p);
                    let sub' = solve_meta_subst_list(sol, sub');
                    let-& s = (s, arrange(arrow_elimination(s, te, p, sub'), r));
                    let-& s = (s, arrange(rotate(s, List.length(ds)), r));
                    check_demo(s, seqs(ds @ [d]))
                }
                | Failure => skip_and_error(s, err(UnificationFailure, r)) 
            }
            }
        }
    | _ => skip_and_error(s, err(InapplicableUse, r))
    }
}

and use_implicit(s : t, r : range, d : demo) : demo_result = {
    let (c, goal) = goal_tuple(s);
    let-& (s, used_statement) = (s, infer_proven(s, c, d));
    let (s, used_statement) = realize(s, c, used_statement);
    switch(used_statement) {
    | Arrow(te, p) =>
        let-** (sub', ds) = default_demo_subst(r, te);
        let (s, sub') = realize_subst(s, c, sub', te);
        switch(unify(goal, sub(sub', p))) {
            | Success(sol) => {
                let-& s = (s, arrange(solve_metas(s, sol), r));
                let te = solve_meta_tele_list(sol, te);
                let p = solve_meta_tm_list(sol, p);
                let sub' = solve_meta_subst_list(sol, sub');
                let-& s = (s, arrange(arrow_elimination(s, te, p, sub'), r));
                check_demo(s, seqs([d, ...ds]))
            }
            | Failure =>  skip_and_error(s, err(UnificationFailure, r)) 
        }
    | _ => skip_and_error(s, err(InapplicableUse, r))
    }
}

and claim(s, r, z, p, d1, d2) : demo_result = {
    let c = goal_ctx(s);
    let-** ty_elab = tm_of_surface(c, p);
    let-& s = (s, arrange(cut(s, z, ty_elab), r)); 
    let-* s = check_demo(s, d1);
    check_demo(s, d2)
}

and suffices(s, r, z, p, d1, d2) : demo_result = {
    let c = goal_ctx(s);
    let-** ty_elab = tm_of_surface(c, p);
    let-& s = (s, arrange(cut(s, z, ty_elab), r)); 
    let-& s = (s, arrange(rotate(s, 1), r)); 
    let-* s = check_demo(s, d1);
    check_demo(s, d2)
}

and attempt_unification(st : check_state, r : range, t1, t2, cont : check_state => check_result) : check_result = {
    switch(unify(t1, t2)) {
    | Failure => skip_and_error_check(st, err(UnificationFailure, r))
    | Success(sol) =>
        let---& st = (st, arrange(solve_metas(st.s, sol), r));
        let (st, report) = cont(st);
        // let report' = report_solution(report, sol);
        (st, report)
    }
}

and check_prop(st : check_state, r : range, ty_expected) : check_result = {
    attempt_unification(st, r, Typ, ty_expected, st => {
        let---& st = (st, arrange(prop_formation(st.s), r));
        ({s : st.s, subgoals : st.subgoals - 1, despair: 0}, pure_report)
    })
}

and check_typ(st : check_state, r : range, ty_expected) : check_result = {
    attempt_unification(st, r, Typ, ty_expected, st => {
        let---& st = (st, arrange(typ_formation(st.s), r));
        ({s : st.s, subgoals : st.subgoals - 1, despair: 0}, pure_report)
    })
}

and check_in(st : check_state, r : range, c : ctx, a, ty_expected) : check_result = {
    attempt_unification(st, r, Prop, ty_expected, st => {
        let--& a_ty = (st, arrange(infer_typ(c, a), r));
        let---& st = (st, arrange(in_formation(st.s, a_ty), r));
        ({s : st.s, subgoals : st.subgoals - 1 + 2, despair: 0}, pure_report)
    })
}

and check_arrow(st : check_state, r : range, te, ty_expected) : check_result = {
    attempt_unification(st, r, Prop, ty_expected, st => {
        let rec count_valid_tele(te : tele) = switch(te) {
            | EmptyTele => 0
            | ConsP(te1, _, _) => count_valid_tele(te1) + 1
            | ConsT(_, te1, _, te2, _) => count_valid_tele(te1) + count_valid_tele(te2) + 1
        };
        let---& st = (st, arrange(arrow_formation(st.s), r));
        let subgoals = count_valid_tele(te) + 1;
        ({s : st.s, subgoals : st.subgoals - 1 + subgoals, despair: 0}, pure_report)
    })
}

and check_ap(st : check_state, r : range, c : ctx, x : term_index, su, ty_expected) : check_result = {
    let--& (te, ty) = (st, arrange(lookup_index_term(c, x), r));
    let ty_found = sub(su, ty);
    attempt_unification(st, r, ty_found, ty_expected, st => {
        let---& st = (st, arrange(ap_formation(st.s), r));
        let subgoals = tele_length(te);
        ({s : st.s, subgoals : st.subgoals - 1 + subgoals, despair : 0}, pure_report)
    })
}

and check_step(st : check_state, r : range) : check_result = {
    let {s, subgoals, despair} = st;
    let (c, goal) = goal_tuple(s);
    switch(goal) {
    | In(Meta(_, _), _) =>
        let s = Result.get_ok(rotate(s, subgoals - 1));
        ({s, subgoals, despair: despair+1}, pure_report)
    | In(Prop, ty_expected) => check_prop(st, r, ty_expected)
    | In(Typ, ty_expected) => check_typ(st, r, ty_expected)
    | In(In(a, _), ty_expected) => check_in(st, r, c, a, ty_expected)
    | In(Arrow(te, _), ty_expected) => check_arrow(st, r, te, ty_expected)
    | In(Ap(x, su), ty_expected) => check_ap(st, r, c, x, su, ty_expected)
    | In(Nonsense, _) => skip_and_error_check(st, err(CannotCheck(c, goal), r))
    | _ => skip_and_error_check(st, err(InapplicableCheck(c, goal), r))
    }
}

and check_inner(st : check_state, r : range) : check_result = {
    let {s, subgoals, despair} = st;
    if(subgoals == 0) (st, pure_report)
    else if(despair == subgoals && subgoals > 0) {
        let--& s = (st, arrange(skip(s), r));
        let-* s = (s, mk_report([], [err(CannotSolve, r)]))
        check_inner({s, subgoals : subgoals - 1, despair : despair - 1}, r)
    } else {
        let-* st = check_step(st, r);
        check_inner(st, r)
    }
}

and check(s : t, r : range) : demo_result = {
    let (st, re) = check_inner({s, subgoals : 1, despair : 0}, r);
    (st.s, re)
}

and obvious(s : t, r : range) : demo_result = {
    check(s, r)
}

and check_demos(s : t, ds : list(demo)) : demo_result = switch(ds) {
    | [] => (s, pure_report)
    | _ => check_demo(s, seqs(ds))
}

// precondition: the [s.focused] is nonempty
// invariant: the root of returned PD.t is the same as that of [s]
// invariant: the focused of returned PD.t is the tail of that of [s]
and check_demo(s : t, d : demo) : demo_result =
    switch(focused(s)) {
    | Error(_) => (s, mk_report([], [err(NoGoal, range_of_demo(d))]))
    | Ok(j) => 
        switch(d) {
        | Hole(r) =>
            let s' = Result.get_ok(skip(s));
            (s', mk_report([(j, r)], []))
        | Primitive(r, p) => check_primitive(s, r, p)
        | Seq(d1, d2) => 
            let-* s' = check_demo(s, d1);
            check_demo(s', d2)
        | Given(r, entries, d) => given(s, r, entries, d)
        | Claim(r, z, p, d1, d2) => claim(s, r, z, p, d1, d2)
        | Suffices(r, z, p, d1, d2) => suffices(s, r, z, p, d1, d2)
        | Use(r, d, subst) => use(s, r, d, subst)
        | UseImplicit(r, d) => use_implicit(s, r, d)
        | Obvious(r) => obvious(s, r)
        | Tactic(_) =>
            let s' = Result.get_ok(skip(s));
            (s', mk_report([(j, (0, 1))], []))
        | Nonsense(_) => skip_and_no_error(s)
        }
    }

let check_demo_root(ms : PartialDerivation.state, root : judgment, d : demo, complete_range : (int, int), tidy : bool, cte : tele) : (report, tele) = {
    switch(init(ms, root)) {
    | Error(e) => 
        ({
            open_goals: [],
            meta_solutions: [],
            completes: [],
            errors: [{
                message : e, 
                range : complete_range
                }]
        }, cte)
    | Ok(initial) => 
        let (s, r) = check_demo(initial, d);
        let f(goal : judgment) = apply_solution_judgment(s, goal);
        let r = {...r, open_goals: List.map(((goal, r)) => (f(goal), r), r.open_goals)};
        let cte = apply_solution_tele(s, cte);
        let cte = derealize_metas_tele(cte);
        let r' = verify(s, root) ? r : {...r, errors: r.errors @ [{
            message : GoalsRemain, 
            range : complete_range
        }]};
        if(complete(s) && tidy) { 
            ({...r', completes : r'.completes @ [complete_range]}, cte)
        } else (r', cte)
    }
}