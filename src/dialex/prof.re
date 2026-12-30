open Dialogue 

type myinnerstate = {solved : bool};
let init : myinnerstate = {solved: false};
type dia = dialogue(myinnerstate);
type mystate = dialogue_state(myinnerstate);

let q1 : dia = Chunk(seq([
    you("What's a proposition?"), 
    me("A proposition is the kind of thing that could be proven. Think of it as a statement or assertion (which need not be true), such as \"1 + 1 = 2\", \"4 < 2\", or \"all cats are animals.\""), 
    me("In fact, the statement of theorem-i itself, (p : prop) -> p -> p, is a good example of a proposition.")]));

let q2 : dia = Chunk(seq([
    you("What does the colon mean?"),
    me("The colon signifies <em>type membership</em>. It means that p is a proposition, that is, that p is a member of type prop."),
    ]));

let q3 : dia = Chunk(seq([
    you("What does the arrow mean?"),
    me("The arrow signifies a hypothetical statement. It means that the right-hand side of the arrow is true, provided the left-hand side. This corresponds to statements in English of the form \"for every _, _,\" \"if _, then _,\" etc."),
    ]));

let s1 : dia = seq([
    me("Hello there!"), 
    you("Hello!"), 
    me("I'm M, your interactive tutor. My goal is to share with you a bit of the beauty of logic."),
    me("We will be conducting our lessons on the <em>Blackboard</em>. That's the panel above this dialogue box."),
    me("The Blackboard has special powers. It will give you feedback on the reasoning you type into it. It's like magic. You'll see."),
    me("Your first task is to prove this theorem. Let's break it down."),
    me("Line 2 begins with the name of the theorem: \"theorem-i\""),
    me("Then comes a semicolon, which separates the theorem from its statement."),
    me("Then comes the statement. I pronounce it \"for all propositions p, if p, then p.\""),
    alt([q1, you("")]),
    alt([q2, you("")]),
    alt([q3, you("")]),
    me("Your proof of the statement will go between \"by\" and \"end\", where the purple question mark currently is."),
    me("This purple question mark is a <em>hole</em>, a missing part of a proof. Click on it."),
    me("The panel on the left of the screen, the <em>info panel</em>, now shows information about this hole. The <em>goal</em> is the proposition that this part of the proof is supposed to prove. Currently, the goal is the same as the statement of theorem-i."),
    me("Below the goal is the context, which is currently empty and which I will explain shortly."),
    me("The first step in writing this proof is to insert this line above the hole: \"given p : prop.\" Type that in, and don't forget the period at the end."),
    you("I typed it in."),
    me("Now click on the hole again. Notice how the goal and the context have changed. The goal is now the right-hand side of the original goal's arrow, and the context is the left-hand side."),
    me("The next step is to insert this line above the hole: \"given h ; p.\""),
    you("I've done so."),
    me("Inspect the hole once more. Our goal is simply the proposition p, and our context has two lines: h ; p and p : prop."),
    me("The context lists the objects we can refer to at this point in the proof and the assumed facts we can use at this point in the proof."),
    me("Objects are displayed as their name and type, separated by a colon. Assumptions are displayed as their name and statement, separated by a semicolon."),
    me("Now it is time for the final step in the proof. We need to prove p, and our context includes an assumed fact stating p. So we can complete the proof by simply invoking this fact."),
    me("Replace the hole with \"h\", the name we gave to our assumption of p."),
    ])

let s2 = seq([
    me("Excellent! I know that was a lot to process, but don't worry if you didn't understand everything. You'll get more practice with these concepts."),
    me("Let's move on to the next example."),
    PuterSaysEnv(S("imp2")),
])

let errorchunk : dia = Loop(Chunk(seq([PlayerSaysEnv(S("explain_error")), me("This is an error"), you("")])));
let solvechunk_imp1 : dia = Chunk(seq([Check(s => s.solved, you("It worked!")), s2]));
let mydia_imp1 : dia = par([solvechunk_imp1, s1, errorchunk]);


let s3 = seq([
    me("Now it's your turn. <a href = \"https://en.wikipedia.org/wiki/Alonzo_Church\">link</a>"),
])

let s4 = seq([
    me("Well done!"),
])

let solvechunk_imp2 : dia = Chunk(seq([Check(s => s.solved, you("I did it!")), s4]));
let mydia_imp2 : dia = par([solvechunk_imp2, s3, errorchunk]);

let myinit(level : string) : mystate = switch(level) {
    | "imp1" => (init, mydia_imp1, Loop(me("DONE.")))
    | "imp2" => (init, mydia_imp2, Loop(me("DONE.")))
    | _ => (init, me(""), Loop(me("DONE.")))
}
