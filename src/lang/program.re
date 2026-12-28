open Kernel.Term
open Kernel.Deriv
open Demo
open Elab

type surface_program = 
    | SurfaceEmpty 
    | SurfaceAssume(range, bool, surface_demo_tele, surface_program)
    | SurfaceConstruct(range, bool, list(surface_tele_entry), demo, surface_program)
    | SurfaceProve(range, bool, name, surface_tm, demo, surface_program)

type program = 
    | Empty 
    | Assume(range, bool, tele, list(demo), program)
    | Construct(range, bool, tele, demo, program)
    | Prove(range, bool, name, tm, demo, program)

// let rec signature_of_surface(c : ctx, s : surface_signature) : (ctx, signature) = switch(s) {
//     | [] => (c, [])
//     | [(x, ty, a),...s'] => {
//         let ty_elab = tm_of_surface(c, ty);
//         let c' = Cons(c, x, ty_elab, a);
//         let (c'', s'') = signature_of_surface(c', s');
//         (c'', [(x, ty_elab), ...s''])
//     }
// }


let goal_of_surface_signature(c : ctx, te : list(surface_tele_entry)) : tm = {
    let (te', _) = contained_tele_of_surface(Cons(Cons(c, EmptyTele), EmptyTele), te);
    let m_prop = ConsT(Explicit, EmptyTele, Name("M"), EmptyTele, Prop);
    let portal = ConsP(EmptyTele, Name("_"), Arrow(te', var(2, 0)));
    Arrow(m_prop, Arrow(portal, var(1, 0)))
}


type program_check_report = list(report);

let rec check_program (c : ctx, p : program) : (program_check_report, ctx) = {
    switch(p) {
    | Empty => ([], c)
    | Assume(r, tidy, te, ds, p) =>
        let (ms, te) = PartialDerivation.init_tele(Cons(c, te), te);
        let goal = In(Arrow(ConsT(Explicit, EmptyTele, Name("%M"), EmptyTele, Prop), Arrow(wkn_tele(1, te), var(1,0))), Prop);
        let (block, cte) = check_demo_root(ms, J(c, goal), seqs([Primitive(r, ArrowForm([Obvious(r), Primitive(r, ArrowForm(ds))])), Obvious(r)]), r, tidy, te);
        let (blocks, c') = check_program(Cons(c, cte), p);
        ([block,... blocks], c')
    | Construct(r, tidy, te, d, p) =>
        let (ms, te) = PartialDerivation.init_tele(Cons(c, te), te);
        let m_prop = ConsT(Explicit, EmptyTele, Name("M"), EmptyTele, Prop);
        let portal = ConsP(EmptyTele, Name("_"), Arrow(wkn_tele(1, wkn_tele(1, te)), var(2, 0)));
        let goal = Arrow(m_prop, Arrow(portal, var(1, 0)))
        let (block, cte) = check_demo_root(ms, J(c, goal), d, r, tidy, te);
        let (blocks, c') = check_program(Cons(c, cte), p);
        ([block,... blocks], c')
    | Prove(r, tidy, z, goal, d, p) => 
        let (ms, goal) = PartialDerivation.init_tm(c, goal);
        let (block, cte) = check_demo_root(ms, J(c, goal), d, r, tidy, ConsP(EmptyTele, z, wk(goal)));
        let (blocks, c') = check_program(Cons(c, cte), p);
        ([block,... blocks], c')
    }
}

let rec program_of_surface (c : ctx, p : surface_program) : (program, list(ranged_error)) = switch(p) {
    | SurfaceEmpty => (Empty, [])
    | SurfaceAssume(r, tidy, te, p) =>
        let** dte' = contained_demo_tele_of_surface(c, te);
        let (te', ds) = split_demo_tele(c, dte');
        let** p' = program_of_surface(Cons(c, te'), p);
        (Assume(r, tidy, te', ds, p'), [])
    | SurfaceConstruct(r, tidy, te, d, p) => 
        let** te' = contained_tele_of_surface(c, te);
        let** p' = program_of_surface(Cons(c, te'), p);
        (Construct(r, tidy, te', d, p'), [])
    | SurfaceProve(r, tidy, z, a, d, p) => 
        let (a', es) = tm_of_surface(c, a);
        let te = ConsP(EmptyTele, z, a');
        let** p' = program_of_surface(Cons(c, te), p);
        (Prove(r, tidy, z, a', d, p'), es)
}