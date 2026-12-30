open Lang.Program
open Lang.Demo
module Term = Kernel.Term;

type error = Term.ranged_error;
type plicit = Term.plicit;
type surface_tele_entry = Term.surface_tele_entry;
let err = Term.err;
let whole_range = Language.whole_range;


let (let*) (f : ('a, list('b)), b : 'a => ('c, list('b))) : ('c, list('b)) = {
    let (a, l1) = f;
    let (c, l2) = b(a);
    (c, l1 @ l2)
}

let consDemoTs (p : plicit, te : surface_demo_tele, zs, args , t, d : demo) : surface_demo_tele = {
    let f(acc : surface_demo_tele, z) : surface_demo_tele = ConsSurfaceDemoT(p, acc, z, args, t, d);
    List.fold_left(f, te, zs)
}

let elab_id(t : Language.abstract_term) : (Option.t(string), list(error)) = {
    switch(t) {
    | Atom(Hole, r) => (None, [err(Missing(SortName), r)])
    | Atom(Ident(x), _) => (Some(x), [])
    | _ => (None, [err(Uninterpretable(SortName), whole_range(t))])
    }
}

let elab_id_span(t : Language.abstract_span) : (Option.t(string), list(error)) = {
    switch(t) {
    | Empty(_, r) => (None, [err(Missing(SortName), r)])
    | Single(_, x, _, _) => elab_id(x)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([x,..._], _, r) => 
        let* x' = elab_id(x);
        (x', [err(Multiple, r)])
    }
}

// let rec elab_id_list(t: Language.abstract_term) = switch(t) {
//     | Atom(Ident(x), _) => ([x], [])
//     | Ap(_, xs1, _, xs2) => 
//         let* xs1' = elab_id_list(xs1);
//         let* xs2' = elab_id_list(xs2);
//         (xs1' @ xs2', [])
//     | _ => ([], [err("Invalid variable", whole_range(t))])
// }

let rec elab_subst_entry_lhs(t : Language.abstract_term) : (Option.t((Term.name, Term.surface_subst_args)), list(error)) = {
    switch(t) {
    | Atom(Ident(z), _) => (Some((Name(z), EmptySurfaceSubstArgs)), [])
    | Ap(_, t, _, Atom(Ident(arg), _)) => 
        let* t' = elab_subst_entry_lhs(t);
        switch(t') {
        | None => (None, [])
        | Some((z, args)) => (Some((z, Term.ConsSurfaceSubstArgs(args, Name(arg)))), [])
        }
    | _ => (None, [err(Uninterpretable(SortSubstLHS), whole_range(t))])
    }
}

and elab_subst_entry(t : Language.abstract_term) : (Option.t(Term.surface_subst_entry), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_subst_entry_span(t);
    | Infix(Assign, _, t1, _, _, t2)  => 
        let* t1' = elab_subst_entry_lhs(t1);
        let* t2' = elab_term(t2);
        switch(t1') {
        | None => (None, [])
        | Some((z, args)) => (Some(Term.SurfaceSubstEntry(z, args, t2')), [])
        }
    | _ => 
        let* t' = elab_term(t);
        (Some(Term.SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t')), [])
    }
}

and elab_subst_entry_span(t : Language.abstract_span) : (Option.t(Term.surface_subst_entry), list(error)) = {
    switch(t) {
    | Empty(_) => (None, [])
    | Single(_ss1, t, _ss2, _r) => elab_subst_entry(t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_subst_entry(t);
        (t', [err(Multiple, r)])
    }
}

and elab_term(t : Language.abstract_term) : (Term.surface_tm, list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_term_span(t)
    | Atom(Meta, r) => (SurfaceMeta(r), [])
    | Atom(Ident(x), r) => (SurfaceAp(r, Name(x), []), [])
    | Atom(Prop, r) => (SurfaceProp(r), [])
    | Atom(Type, r) => (SurfaceTyp(r), [])
    | Infix(In, _, t1, _, _, t2) => 
        let* t1' = elab_term(t1);
        let* t2' = elab_term(t2);
        (Term.SurfaceIn(t1', t2'), [])
    | Ap(r, t1, _, t2) => 
        let* t1' = elab_term(t1);
        let* t2' = elab_subst_entry(t2);
        switch(t1', t2') {
        | (Term.SurfaceAp(r, z, args), None) => (Term.SurfaceAp(r, z, args), [])
        | (Term.SurfaceAp(r, z, args), Some(t2'')) => (Term.SurfaceAp(r, z, args @ [t2'']), [])
        | _ => (SurfaceNonsense, [err(NonVarApHead, r)])
        }
    | Infix(Arrow,_, t1, _, _, t2) => 
        let* t1' = elab_telescope(Explicit, t1);
        let* t2' = elab_term(t2);
        (Term.SurfaceArrow(t1', t2'), [])
    | Infix(Eq, r, t1, _, _, t2) => 
        let* t1' = elab_term(t1);
        let* t2' = elab_term(t2);
        (Term.SurfaceLevelAp(r, Level(0, 0), [SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t1'), SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t2')]), [])
    | Infix(And, r, t1, _, _, t2) => 
        let* t1' = elab_term(t1);
        let* t2' = elab_term(t2);
        (Term.SurfaceLevelAp(r, Level(1, 0), [SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t1'), SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t2')]), [])
    | Infix(Or, r, t1, _, _, t2) => 
        let* t1' = elab_term(t1);
        let* t2' = elab_term(t2);
        (Term.SurfaceLevelAp(r, Level(2, 0), [SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t1'), SurfaceSubstEntry(Name("_"), EmptySurfaceSubstArgs, t2')]), [])
    | Braces(_)
    | Atom(Hole,_) 
    | Atom(Interaction,_) 
    | Atom(Check,_) 
    | Infix(Colon, _, _, _, _, _) 
    | Infix(Semicolon, _, _, _, _, _) 
    | Infix(Assign, _, _, _, _, _) 
    | Infix(At, _, _, _, _, _) 
    | Assume(_) 
    | Construct(_) 
    | Prove(_) 
    | Commas(_) 
    | Given(_)  
    | Witness(_)
    | Direct2(_)
    | Prefix(_) 
    | ColonValid(_)
    | SemicolonValid(_) 
    | Claim(_)
    | ClaimNoName(_)
    | ClaimNoBy(_)
    | ClaimNoNameNoBy(_)
    | Suffices(_)
    | SufficesNoName(_)
    | SufficesNoBy(_)
    | SufficesNoNameNoBy(_) => (SurfaceNonsense, [err(Uninterpretable(SortTerm), whole_range(t))])
    }
}

and elab_term_span(t : Language.abstract_span) : (Term.surface_tm, list(error)) = {
    switch(t) {
    | Empty(_, r) => (SurfaceNonsense, [err(Missing(SortTerm), r)])
    | Single(_, t, _, _) => elab_term(t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_term(t);
        (t', [err(Multiple, r)])
    }
}

and elab_demo_entry_lhs(t : Language.abstract_term) : (Option.t((list(Term.name), surface_demo_tele)), list(error)) = {
    switch(t) {
    | Atom(Ident(z), _) => (Some(([Name(z)], EmptySurfaceDemoTele)), [])
    | Ap(_, t, _, Atom(Ident(z), r)) => 
        let* t' = elab_demo_entry_lhs(t);
        switch(t') {
        | None => (None, [])
        | Some((zs, EmptySurfaceDemoTele)) => (Some((zs @ [Name(z)], EmptySurfaceDemoTele)), [])
        | Some((zs, args)) => (Some((zs, ConsSurfaceDemoP(args, Name("_"), SurfaceAp(r, Name(z), []), Obvious(r)))), [])
        }
    | Ap(_, t1, _, t2) => 
        let* t1' = elab_demo_entry_lhs(t1);
        let* t2' = elab_demo_entry(Explicit, t2);
        switch(t1', t2') {
        | (None, _)
        | (_, None) => (None, [])
        | (Some((zs, args1)), Some(args2)) => (Some((zs, args2(args1))), [])
        }
    | _ => (None, [err(Uninterpretable(SortTeleLHS), whole_range(t))])
    }
}

and elab_demo_entry(p : plicit, t : Language.abstract_term) : (Option.t(surface_demo_tele => surface_demo_tele), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_demo_entry_span(p, t);
    | Braces(_, t) => elab_demo_entry_span(Implicit, t);
    | Infix(Colon, r, x, _, _, t) => 
        let* x' = elab_demo_entry_lhs(x);
        let* t' = elab_term(t);
        switch(x') {
        | None => (None, [])
        | Some((zs, args)) => (Some(dte => consDemoTs(p, dte, zs, args, t', Obvious(r))), [])
        }
    | ColonValid(_, x, _, t, _, d) => 
        let* x' = elab_demo_entry_lhs(x);
        let* t' = elab_term_span(t);
        let* d' = elab_demo(d);
        switch(x') {
        | None => (None, [])
        | Some((zs, args)) => (Some(dte => consDemoTs(p, dte, zs, args, t', d')), [])
        }
    | Infix(Semicolon, r, Atom(Ident(z), _), _, _, t) => 
        let* t' = elab_term(t);
        (Some(dte => ConsSurfaceDemoP(dte, Name(z), t', Obvious(r))), [])
    | SemicolonValid(_, Atom(Ident(z), _), _, t, _, d) => 
        let* t' = elab_term_span(t);
        let* d' = elab_demo(d);
        (Some(dte => ConsSurfaceDemoP(dte, Name(z), t', d')), [])
    | _ => (None, [err(Uninterpretable(SortDemoEntry), whole_range(t))])
    }
}

and elab_demo_entry_span(p : plicit, t : Language.abstract_span) : (Option.t(surface_demo_tele => surface_demo_tele), list(error)) = {
    switch(t) {
    | Empty(_) => (None, [])
    | Single(_ss1, t, _ss2, _r) => elab_demo_entry(p, t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_demo_entry(p, t);
        (t', [err(Multiple, r)])
    }
}

and elab_demo_tele(p : plicit, t : Language.abstract_term) : (Option.t(surface_demo_tele), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_demo_tele_span(p, t);
    | Braces(_, t) => elab_demo_tele_span(Implicit, t);
    | Commas(_, first, _, middle, _, last) => 
        let middles = List.map(elab_demo_entry_span(p), middle);
        let (first', first_errors) = elab_demo_entry(p, first);
        let (last', last_errors) = elab_demo_entry(p, last);
        let middle_terms = List.map(fst, middles);
        let middle_errors = List.concat_map(snd, middles);
        let folder(a, f) = switch(f) {
            | None => a 
            | Some(f) => f(a)
        }
        let dte = List.fold_left(folder, EmptySurfaceDemoTele, [first'] @  middle_terms @ [last']);
        (Some(dte), first_errors @ middle_errors @ last_errors)
    | _ => 
        let* x' = elab_demo_entry(p, t);
        switch(x') {
        | None => (None, [])
        | Some(t') => (Some(t'(EmptySurfaceDemoTele)), [])
        }
    }
}

and elab_demo_tele_span(p : plicit, t : Language.abstract_span) : (Option.t(surface_demo_tele), list(error)) = {
    switch(t) {
    | Empty(_, r) => (None, [err(Missing(SortTerm), r)])
    | Single(_, t, _, _) => elab_demo_tele(p, t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_demo_tele(p, t);
        (t', [err(Multiple, r)])
    }
}

and elab_demo_subst_entry(t : Language.abstract_term) : (Option.t(surface_demo_subst => surface_demo_subst), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_demo_subst_entry_span(t);
    | Infix(Assign, r, t1, _, _, t2) => 
        let* t1' = elab_subst_entry_lhs(t1);
        let* t2' = elab_term(t2);
        switch(t1') {
        | None => (None, [])
        | Some((z, args)) => (Some(ds => ConsSurfaceDemoS(r, ds, z, args, t2')), [])
        }
    | _ => 
        let* d = elab_demo(t);
        (Some(ds => ConsSurfaceDemoD(ds, d)), [])
    }
}

and elab_demo_subst_entry_span(t : Language.abstract_span) : (Option.t(surface_demo_subst => surface_demo_subst), list(error))  = {
    switch(t) {
    | Empty(_, r) => (None, [err(Missing(SortTerm), r)])
    | Single(_, t, _, _) => elab_demo_subst_entry(t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_demo_subst_entry(t);
        (t', [err(Multiple, r)])
    }
}

and elab_demo_subst(t : Language.abstract_term) : (Option.t(surface_demo_subst), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_demo_subst_span(t);
    | Commas(_, first, _, middle, _, last) => 
        let middles = List.map(elab_demo_subst_entry_span, middle);
        let (first', first_errors) = elab_demo_subst_entry(first);
        let (last', last_errors) = elab_demo_subst_entry(last);
        let middle_terms = List.map(fst, middles);
        let middle_errors = List.concat_map(snd, middles);
        let folder(a, f) = switch(f) {
            | None => a 
            | Some(f) => f(a)
        }
        let dte = List.fold_left(folder, EmptySurfaceDemoSubst, [first'] @  middle_terms @ [last']);
        (Some(dte), first_errors @ middle_errors @ last_errors)
    | _ => 
        let* x' = elab_demo_subst_entry(t);
        switch(x') {
        | None => (None, [])
        | Some(t') => (Some(t'(EmptySurfaceDemoSubst)), [])
        }
    }
}

and elab_demo_subst_span(t : Language.abstract_span) : (Option.t(surface_demo_subst), list(error)) = {
    switch(t) {
    | Empty(_, r) => (None, [err(Missing(SortTerm), r)])
    | Single(_, t, _, _) => elab_demo_subst(t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_demo_subst(t);
        (t', [err(Multiple, r)])
    }
}

and build_claim(claim : bool, r, z : Option.t(Language.abstract_span), lemma, d1 : Option.t(Language.abstract_span), d2) = {
    let* z'' = {
        switch(z) {
        | None => ("_", [])
        | Some(z2) => 
            let* z' = elab_id_span(z2);  
            switch(z') {
            | None => ("_", [])
            | Some(z') => (z', [])
            }
        }
    };
    let* lemma' = elab_term_span(lemma);
    let* d1' = switch(d1) {
        | None => (Obvious(r), [])
        | Some(d1') => elab_demo_span(d1')
    };
    let* d2' = elab_demo(d2);
    claim ? (Claim(r, Term.Name(z''), lemma', d1', d2'), []) : (Suffices(r, Term.Name(z''), lemma', d1', d2'), [])
}

and elab_demo(t : Language.abstract_term) : (demo, list(error)) = {
    switch(t) {
    | Atom(Hole, r) => (Hole(r), [])
    | Atom(Interaction, r) => (Hole(r), [])
    | Parens(_, s) => elab_demo_span(s)
    | Prefix(ArrowIntro, r, _, d) => 
        let* d' = elab_demo(d);
        (Primitive(r, ArrowIntro(d')), [])
    | Commas(_, first, _, middle, _, last) => 
        let middles = List.map(elab_demo_span, middle);
        let (first', first_errors) = elab_demo(first);
        let (last', last_errors) = elab_demo(last);
        let middle_demos = List.map(fst, middles);
        let middle_errors = List.concat_map(snd, middles);
        let demo = seqs([first'] @ middle_demos @ [last']);
        (demo, first_errors @ middle_errors @ last_errors)
    | Given(r, dte, _, d) => 
        let* dte' = elab_demo_tele_span(Explicit, dte);
        let* d' = elab_demo(d);
        switch(dte') {
        | None => (d', [])
        | Some(dte'') => (Given(r, dte'', d'), [])
        }
    | Atom(Ident(z), r) => (Primitive(r, Hyp(Name(z))), [])
    | Ap(r, d, _, s) => 
        let* d' = elab_demo(d);
        let* s' = elab_demo_subst(s);
        switch(s') {
        | None => (d', [])
        | Some(s'') => (Use(r, d', s''), [])
        }
    | Claim(r, z, lemma, d1, _, d2) => build_claim(true, r, Some(z), lemma, Some(d1), d2)
    | ClaimNoName(r, lemma, d1, _, d2) => build_claim(true, r, None, lemma, Some(d1), d2)
    | ClaimNoBy(r, z, lemma, _, d2) => build_claim(true, r, Some(z), lemma, None, d2)
    | ClaimNoNameNoBy(r, lemma, _, d2) => build_claim(true, r, None, lemma, None, d2)
    | Suffices(r, z, lemma, d1, _, d2) => build_claim(false, r, Some(z), lemma, Some(d1), d2)
    | SufficesNoName(r, lemma, d1, _, d2) => build_claim(false, r, None, lemma, Some(d1), d2)
    | SufficesNoBy(r, z, lemma, _, d2) => build_claim(false, r, Some(z), lemma, None, d2)
    | SufficesNoNameNoBy(r, lemma, _, d2) => build_claim(false, r, None, lemma, None, d2)
    | _ => (Nonsense(whole_range(t)), [err(Uninterpretable(SortDemo), whole_range(t))])
    // | Atom(Ident(x), r) => (HypProp(r, Name(x), Obvious(r)), [])
    // | Atom(Check,r) => (Tactic(r, Check, []), [])
    // | Direct2(r, d1, _, d2) =>
    //     let* d1' = elab_demo_span(d1);
    //     let* d2' = elab_demo(d2);
    //     (Tactic(r, Direct, [d1', d2']), [])
    // | Direct1(r, _, d) =>
    //     let* d' = elab_demo(d);
    //     (Tactic(r, Direct, [d']), [])
    // | Ap(r, t1, _, t2) =>
    //     let* t1' = elab_demo(t1);
    //     let* t2' = elab_demo(t2);
    //     (Use(r, t1', t2'), [])
    // | Witness(r, t, _, d) => 
    //     let* t' = elab_term_span(t);
    //     let* d' = elab_demo(d);
    //     (Tactic(r, Witness(t'), [Obvious(r), d']), [])
    // | Infix(At, r, t1, _, _, t2) => 
    //     let* t1' = elab_demo(t1);
    //     let* t2' = elab_term(t2);
    //     (At(r, t1', t2', Obvious(r)), [])
    // | Atom(Prop,_) 
    // | Atom(Type,_) 
    // | Infix(In, _, _, _, _, _) 
    // | Infix(Colon, _, _, _, _, _) 
    // | Infix(Semicolon, _, _, _, _, _) 
    // | Infix(Assign, _, _, _, _, _) 
    // | Infix(Arrow, _, _, _, _, _)
    // | Assume(_) 
    // | Construct(_) 
    // | Prove(_) 
    // | Commas(_) => (Nonsense(whole_range(t)), [err("Invalid demonstration", whole_range(t))])
    }
}

and elab_demo_span(t : Language.abstract_span) : (demo, list(error)) = {
    switch(t) {
    | Empty(_, r) => (Hole(r), [])
    | Single(_ss1, t, _ss2, _r) => elab_demo(t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([d,..._], _, r) => 
        let* d' = elab_demo(d);
        (d', [err(Multiple, r)])
    }
}

and elab_entry_lhs(t : Language.abstract_term) : (Option.t((list(Term.name), list(surface_tele_entry))), list(error)) = {
    switch(t) {
    | Atom(Ident(z), _) => (Some(([Name(z)], [])), [])
    | Ap(_, t, _, Atom(Ident(z), r)) => 
        let* t' = elab_entry_lhs(t);
        switch(t') {
        | None => (None, [])
        | Some((zs, [])) => (Some((zs @ [Name(z)], [])), [])
        | Some((zs, args)) => (Some((zs, args @ [Term.SurfaceTeleEntryP(Name("_"), SurfaceAp(r, Name(z), []))])), [])
        }
    | Ap(_, t1, _, t2) => 
        let* t1' = elab_entry_lhs(t1);
        let* t2' = elab_entry(Explicit, t2);
        switch(t1', t2') {
        | (None, _)
        | (_, None) => (None, [])
        | (Some((zs, args1)), Some(args2)) => (Some((zs, args1 @ [args2])), [])
        }
    | _ => (None, [err(Uninterpretable(SortTeleLHS), whole_range(t))])
    }
}

and elab_entry(p : plicit, t : Language.abstract_term) :  (Option.t(surface_tele_entry), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_entry_span(p, t);
    | Braces(_, t) => elab_entry_span(Implicit, t);
    | Infix(Colon, _, x, _, _, t) => 
        let* x' = elab_entry_lhs(x);
        let* t' = elab_term(t);
        switch(x') {
        | None => (None, [])
        | Some((zs, args)) => (Some(Term.SurfaceTeleEntryT(p, zs, args, t')), [])
        }
    | Infix(Semicolon, _, Atom(Ident(z), _), _, _, t) => 
        let* t' = elab_term(t);
        (Some(Term.SurfaceTeleEntryP(Name(z), t')), [])
    | _ => 
        let* t' = elab_term(t);
        (Some(Term.SurfaceTeleEntryP(Name("_"), t')), [])
    }
}

and elab_entry_span(p : plicit, t : Language.abstract_span) : (Option.t(surface_tele_entry), list(error)) = {
    switch(t) {
    | Empty(_) => (None, [])
    | Single(_ss1, t, _ss2, _r) => elab_entry(p, t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) => 
        let* t' = elab_entry(p, t);
        (t', [err(Multiple, r)])
    }
}

and elab_telescope(p : plicit, t : Language.abstract_term) : (list(surface_tele_entry), list(error)) = {
    switch(t) {
    | Parens(_, t) => elab_telescope_span(p, t);
    | Braces(_, t) => elab_telescope_span(Implicit, t);
    | Commas(_, first, _, middle, _, last) => 
        let middles = List.map(elab_entry_span(p), middle);
        let (first', first_errors) = elab_entry(p, first);
        let (last', last_errors) = elab_entry(p, last);
        let middle_terms = List.map(fst, middles);
        let middle_errors = List.concat_map(snd, middles);
        (List.filter_map(x => x, [first'] @  middle_terms @ [last']), first_errors @ middle_errors @ last_errors)
    | _ => 
        let* x' = elab_entry(p, t);
        switch(x') {
        | None => ([], [])
        | Some(t') => ([t'], [])
        }
    }
}

and elab_telescope_span(p : plicit, t : Language.abstract_span) : (list(surface_tele_entry), list(error)) = {
    switch(t) {
    | Empty(_) => ([], [])
    | Single(_ss1, t, _ss2, _r) => elab_telescope(p, t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t,..._], _, r) =>
        let* sg = elab_telescope(p, t);
        (sg, [err(Multiple, r)])
    }
}

let rec elab_program(t : Language.abstract_term) : (surface_program, list(error)) = {
    switch(t) {
    | Parens(_, t) => elab(t);
    | Atom(Hole, _) 
    | Atom(Interaction, _) => (SurfaceEmpty, [])
    | Assume(r, sg, _, p) => 
        let (sg', es) = elab_demo_tele_span(Explicit, sg);
        let* p' =  elab_program(p);
        switch(sg') {
        | None => (p', es)
        | Some(sg'') => (SurfaceAssume(r, es == [], sg'', p'), es) 
        }
    | Construct(r, sg, demo, _, p) => 
        let (sg', es) = elab_telescope_span(Explicit, sg);
        let* demo' =  elab_demo_span(demo);
        let* p' =  elab_program(p);
        (SurfaceConstruct(r, es == [], sg', demo', p'), es)
    | Prove(r, Single(_, Infix(Semicolon, _, Atom(Ident(z), _), _, _, t), _, _), demo, _, p) => 
        let (t', es) = elab_term(t);
        let* demo' =  elab_demo_span(demo);
        let* p' =  elab_program(p);
        (SurfaceProve(r, es == [], Name(z), t', demo', p'), es)
    | Prove(r, _, _, _, p) => 
        let* p' =  elab_program(p);
        (p', [{range: r, message: ProveBlockShape}])
    | _ => (SurfaceEmpty, [err(Uninterpretable(SortProgram), whole_range(t))])
    }
}

and elab(t : Language.abstract_span) : (surface_program, list(error)) = {
    switch(t) {
    | Empty(_) => (SurfaceEmpty, [])
    | Single(_ss1, t, _ss2, _r) => elab_program(t)
    | Multiple([], _, _) => failwith("impossible")
    | Multiple([t, ... _], _, r) => 
        let* p = elab_program(t);
        (p, [err(Multiple, r)])
    }
}