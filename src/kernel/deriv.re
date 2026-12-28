open Meta
open Term
open Print

module PartialDerivation : {
    type t; 
    type state;
    let init_tele : (ctx, tele) => (state, tele);
    let init_tm : (ctx, tm) => (state, tm);
    let init : (state, judgment) => result(t, error);
    let verify : (t, judgment) => bool;
    let complete : t => bool;
    let focused : t => result(judgment, error);
    let goal : t => judgment;
    let goal_tuple : t => (ctx, tm);
    let goal_ctx : t => ctx;
    let goal_prop : t => tm;

    let skip : t => result(t, error);
    let unskip : t => result(t, error);
    let rotate : (t, int) => result(t, error);

    let fresh_meta : (t, ctx) => (t, meta)
    let realize : (t, ctx, tm) => (t, tm)
    let realize_tele : (t, ctx, tele) => (t, tele)
    let realize_subst : (t, ctx, subst, tele) => (t, subst)
    let solve_meta : (t, meta, tm) => result(t, error)
    let solve_metas : (t, list((meta, tm))) => result(t, error)
    let apply_solution_tele : (t, tele) => tele
    let apply_solution_judgment : (t, judgment) => judgment

    let weaken : (t, tm) => result(t, error);
    let cut : (t, name, tm) => result(t, error);

    let hyp : (t, hyp_index) => result(t, error);
    let in_formation : (t, tm) => result(t, error);
    let prop_formation : t => result(t, error);
    let typ_formation : t => result(t, error);    
    let arrow_formation : t => result(t, error);
    let arrow_introduction : (~te' : Option.t(tele)=?, t) => result(t, error);
    let arrow_elimination : (t, tele, tm, subst) => result(t, error);
    let ap_formation : t => result(t, error);
} = {
    module MetaSet = Set.Make(Meta);
    
    type state = metastate;
    
    // invariant: all terms have correct arities
    type t = {
        solved_metas : MetaMap.t(tm),
        unsolved_metas : metastate,
        skipped : list(judgment),
        focused : list(judgment),
        root : judgment,
    }

    let init_tele(c : ctx, te : tele) : (state, tele) = {
        let (te, ms) = realize_metas_tele(c, te, {contexts: MetaMap.empty, count : 0});
        (ms, te)
    }

    let init_tm(c : ctx, t : tm) : (state, tm) = {
        let (t, ms) = realize_metas_tm(c, t, {contexts: MetaMap.empty, count : 0});
        (ms, t)
    }

    let init (ms : state, j : judgment) : result(t, error) = {
        let arity_errors = arity_check_judgment(j, ms.contexts);
        if(arity_errors != []) {
            Error(InvalidRoot(arity_errors))
        } else {
            let (goal, ms) = realize_metas_judgment(j, ms);
            Ok({
                solved_metas : MetaMap.empty,
                unsolved_metas : ms,
                skipped : [],
                focused : [goal],
                root : j,
            })
        }
    }

    let verify (s : t, j : judgment) = {
        s.focused == [] && s.root == j
    }

    let complete (s : t) = {
        s.focused == [] && s.skipped == []
    }

    let focused (s : t) : result(judgment, error) = {
        switch(s.focused) {
            | [h, ..._] => Ok(h)
            | [] => Error(NoGoal)
        }
    }
    let goal(s : t) : judgment = Result.get_ok(focused(s));
    let goal_tuple(s : t) : (ctx, tm) = {
        let J(c, goal) = goal(s);
        (c, goal)
    }
    let goal_ctx(s : t) : ctx = ctx_of_judgment(goal(s));
    let goal_prop(s : t) : tm = type_of_judgment(goal(s));


    let skip (s : t) : result(t, error) = {
        switch(s.focused) {
            | [h, ... t] => Ok({...s,
                skipped: [h, ...s.skipped],
                focused: t,
            })
            | [] => Error(CantSkip)
        }
    }

    let unskip (s : t) : result(t, error) = {
        switch(s.skipped) {
            | [h, ... t] => Ok({...s,
                focused: [h, ...s.focused],
                skipped: t,
            })
            | [] => Error(CantUnskip)
        }
    }

    let rec insert_at(a : 'a, l : list('a), n : int) : Option.t(list('a)) = {
        if(n < 0) None else 
        if(n == 0) Some([a, ...l]) else 
        switch(l) {
        | [] => None
        | [h, ...t] => 
            switch(insert_at(a, t, n-1)) {
            | None => None 
            | Some(t') => Some([h,...t'])
            }
        }
    }

    let rotate(s : t, n : int) : result(t, error) = {
        switch(s.focused) {
        | [] => Error(CantSwap)
        | [h, ...t] => 
            switch(insert_at(h, t, n)) {
            | None => Error(CantSwap)
            | Some(focused) => Ok({...s, focused})
            }
        }
    }

    let fresh_meta (s : t, c : ctx) : (t, meta) = {
        let m = Meta.mint(s.unsolved_metas.count);
        let s' = {...s,
            unsolved_metas: {contexts: MetaMap.add(m, c, s.unsolved_metas.contexts), count: s.unsolved_metas.count+1},
        };
        (s', m)
    }

    let realize(s : t, c : ctx, t : tm) : (t, tm) = {
        let (t', unsolved_metas) = realize_metas_tm(c, t, s.unsolved_metas);
        ({...s, unsolved_metas}, t')
    }
    let realize_tele(s : t, c : ctx, te : tele) : (t, tele) = {
        let (te', unsolved_metas) = realize_metas_tele(c, te, s.unsolved_metas);
        ({...s, unsolved_metas}, te')
    }
    let realize_subst(s : t, c : ctx, sub : subst, te : tele) : (t, subst) = {
        let (sub', unsolved_metas) = realize_metas_subst(c, sub, te, s.unsolved_metas);
        ({...s, unsolved_metas}, sub')
    }

    let solve_meta (s : t, m : meta, t : tm) : result(t, error) = {
        let unsolved_metas = {contexts: MetaMap.remove(m, s.unsolved_metas.contexts), count: s.unsolved_metas.count};
        switch(MetaMap.find_opt(m, s.unsolved_metas.contexts)) {
        | None => Error(MetaAlreadySolved)
        | Some(m_ctx) => 
            let arity_errors = arity_check(m_ctx, t, unsolved_metas.contexts);
            if(arity_errors == []) {
                let (t, unsolved_metas) = realize_metas_tm(m_ctx, t, unsolved_metas);
                let sol = MetaMap.of_list([(m, t)]);
                let solved_metas_updated = MetaMap.map(solve_meta_tm(sol), s.solved_metas);
                let solved_metas = MetaMap.add(m, t, solved_metas_updated);
                let skipped = List.map(solve_meta_judgment(sol), s.skipped);
                let focused = List.map(solve_meta_judgment(sol), s.focused);
                Ok({...s, 
                    solved_metas,
                    unsolved_metas,
                    skipped, 
                    focused,
                })
            } else {
                Error(InvalidSolve(arity_errors))
            }
        }
    }

    let solve_metas(s : t, sol : list((meta, tm))) : result(t, error) = {
        let f(re : result(t, error), (m, t)) = {
            let* s = re;
            solve_meta(s, m, t)
        };
        List.fold_left(f, Ok(s), sol);
    }

    let apply_solution_tele(s : t, te : tele) : tele = solve_meta_tele(s.solved_metas, te)
    let apply_solution_judgment(s : t, j : judgment) : judgment = solve_meta_judgment(s.solved_metas, j)

    let metas_refine (s : t, f : judgment => result((list(judgment), metastate), error)) : result(t, error) = {
        switch(s.focused) {
            | [h, ... t] => 
                Result.map(((fh, ms)) => {...s,
                    focused: fh @ t,
                    unsolved_metas: ms
                }, f(h))
            | [] => Error(NoGoal)
        }
    }

    let refine (s : t, f : judgment => result(list(judgment), error)) : result(t, error) = 
        metas_refine(s, j => Result.map(fj => (fj, s.unsolved_metas), f(j)))

    let weaken (s : t, p : tm) : result(t, error) = refine(s, j => {
        switch(j) {
        | J(Cons(c, _), p_goal) when equiv(p_goal, wk(p)) => Ok([J(c, p)]) 
        | J(Cons(_), _) => Error(InvalidWeaken)
        | _ => Error(EmptyWeaken)
        }
    })

    let cut (s : t, z : name, lemma : tm)  : result(t, error) = metas_refine(s, j => {
        let J(c, goal) = j;
        let arity_errors = arity_check(c, lemma, s.unsolved_metas.contexts);
        if(arity_errors != []) {
            Error(InvalidClaim(arity_errors))
        } else {
            let (lemma, ms') = realize_metas_tm(c, lemma, s.unsolved_metas);
            Ok(([J(c, lemma), J(Cons(c, ConsP(EmptyTele, z, wk(lemma))), wk(goal))], ms'))
        }
    })

    let hyp (s : t, i : hyp_index) : result(t, error) = refine(s, j => {
        let J(c, p) = j;
        let* found = lookup_index_prop(c, i);
        if (equiv(found, p)) Ok([]) else Error(InconsistentHyp(c, found, p))
    })


    let in_formation (s : t, ty2 : tm) : result(t, error) = metas_refine(s, j => {
        let J(c, _) = j;
        let arity_errors = arity_check(c, ty2, s.unsolved_metas.contexts);
        if(arity_errors != []) {
            Error(InvalidTerm(arity_errors))
        } else {
            let (ty2, ms') = realize_metas_tm(c, ty2, s.unsolved_metas);
            switch(j) {
            | J(c, In(In(a, ty1), Prop)) => Ok(([J(c, In(ty1, Typ)), J(c, In(a, ty2))], ms'))
            | J(c, In(In(_), t)) => Error(InconsistentFormation(HeadIn, c, t))
            | J(_, In(_, _)) => Error(InapplicableFormation(HeadIn))
            | _ => Error(FormationNotFormation(HeadIn))
            }
        }
    })

    let prop_formation (s : t)  : result(t, error) = refine(s, j => {
        switch(j) {
        | J(_, In(Prop, Typ)) => Ok([])
        | J(c, In(Prop, t)) => Error(InconsistentFormation(HeadProp, c, t))
        | J(_, In(_, _)) => Error(InapplicableFormation(HeadProp))
        | _ => Error(FormationNotFormation(HeadProp))
        }
    })

    let typ_formation (s : t)  : result(t, error) = refine(s, j => {
        switch(j) {
        | J(_, In(Typ, Typ)) => Ok([])
        | J(c, In(Typ, t)) => Error(InconsistentFormation(HeadTyp, c, t))
        | J(_, In(_, _)) => Error(InapplicableFormation(HeadTyp))
        | _ => Error(FormationNotFormation(HeadTyp))
        }
    })

    let rec valid_tele(c : ctx, te : tele) = switch(te) {
        | EmptyTele => []
        | ConsP(te1, _, p) => valid_tele(c, te1) @ [J(c, In(p, Prop))]
        | ConsT(_, te1, _, te2, t) => valid_tele(c, te1) @ valid_tele(Cons(c, te2), te2) @ [J(Cons(c, te2), In(t, Typ))]
    }

    let arrow_formation (s : t) : result(t, error) = refine(s, j => {
        let J(c, ty) = j;
        switch(ty) {
        | In(Arrow(te, p), Prop) => Ok(valid_tele(Cons(c, te), te) @ [J(Cons(c, te), In(p, Prop))])
        | In(Arrow(_), t) => Error(InconsistentFormation(HeadArrow, c, t))
        | In(_) => Error(InapplicableFormation(HeadArrow))
        | _ => Error(FormationNotFormation(HeadArrow))
        }
    })

    let arrow_introduction (~te' : Option.t(tele) = None, s : t) : result(t, error) = refine(s, j => {
        let J(c, ty) = j;
        switch(ty) {
        | Arrow(te, p) => 
            switch(te') {
            | None => Ok(valid_tele(Cons(c, te), te) @ [J(Cons(c, te), p)])
            | Some(te') when equiv_tele(te, te') => Ok(valid_tele(Cons(c, te'), te') @ [J(Cons(c, te'), p)])
            | Some(_) => Error(IncorrectPremises)
            }
        | _ => Error(InapplicableIntroduction(HeadArrow))
        }
    })

    let rec subst_tele(c : ctx, s : subst, te : tele) : list(judgment) = switch(s, te) {
        | (EmptySubst, EmptyTele) => []
        | (s, ConsP(te', _, p)) => subst_tele(c, s, te') @ [J(c, p)]
        | (ConsSubst(s', _, args, t), ConsT(_, te', _, te2, ty)) when compatible_args(args, te2) => subst_tele(c, s', te') @ [J(Cons(c, te2), In(t, ty))]
        | _ => failwith("misaligned")
    }

    let arrow_elimination (s : t, te : tele, p : tm, su : subst) : result(t, error) = metas_refine(s, j => {
        let J(c, goal) = j;
        let arity_errors = arity_check(c, Arrow(te, p), s.unsolved_metas.contexts);
        if(arity_errors != []) {
            Error(InvalidTerm(arity_errors))
        } else {
            let sub_arity_errors = arity_check_subst(c, su, te, s.unsolved_metas.contexts);
            if(sub_arity_errors != []) {
                Error(InvalidInstantiation(sub_arity_errors))
            } else {
                let (te, ms1) = realize_metas_tele(Cons(c, te), te, s.unsolved_metas);
                let (p, ms2) = realize_metas_tm(Cons(c, te), p, ms1);
                let (su, ms') = realize_metas_subst(c, su, te, ms2);
                let subp = sub(su, p);
                if(equiv(goal, subp)) { Ok(([J(c, Arrow(te, p))] @ subst_tele(c, su, sub_tele(su, te)), ms')) } 
                else { Error(InconsistentArrowElimination(c, goal, subp)) } 
            }
        }
    })

    let ap_formation (s : t) : result(t, error) = refine(s, j => {
        let J(c, goal) = j;
        switch(goal) {
        | In(Ap(i, su), ty_expected) =>
            let* (te, ty) = lookup_index_term(c, i);
            let ty_found = sub(su, ty);
            if (equiv(ty_found, ty_expected))
                Ok(subst_tele(c, su, sub_tele(su, te)))
            else Error(InconsistentAp(c, ty_found, ty_expected))
        | In(_) => Error(InapplicableFormation(HeadAp))
        | _ => Error(FormationNotFormation(HeadAp))
        }
    })
}

open PartialDerivation


let string_of_goal_ctx(s : t) = string_of_ctx(goal_ctx(s));
let string_of_goal_type(s : t) = string_of_term(goal_ctx(s), goal_prop(s));
let rec string_of_goal_types(s : t) = {
    switch(skip(s)) {
    | Ok(s') => string_of_term(goal_ctx(s), goal_prop(s)) ++ {
        switch(skip(s')) {
        | Ok(_) => "\n\n > " ++ string_of_goal_types(s')
        | Error(_) => ""
        }
    }
    | Error(_) => ""
    }
}