open Program 
open Demo

let check_surface_program (~c : Kernel.Term.ctx = Empty, p : surface_program) : (program_check_report, Kernel.Term.ctx) = {
    let (p', es) = program_of_surface(c, p);
    let (report, c) = check_program(c, p');
    ([{open_goals: [], meta_solutions: [], errors: es, completes: []}] @ report, c)
}