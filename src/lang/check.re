open Program 
open Demo

let check_surface_program (p : surface_program) : program_check_report = {
    let (p', es) = program_of_surface(Empty, p);
    [{open_goals: [], meta_solutions: [], errors: es, completes: []}] @ check_program(Empty, p')
}