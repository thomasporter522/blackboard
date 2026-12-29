open Dialogue 

type myinnerstate = {solved : bool};
let init : myinnerstate = {solved: false};
type dia = dialogue(myinnerstate);
type mystate = dialogue_state(myinnerstate);

let q1 : dia = Chunk(seq([
    you("What's a proposition?"), 
    me("A proposition is the kind of thing that could be proven. Think of it as a statement or assertion (which need not be true), such as \"1 + 1 = 2\", \"3 < 4\", or \"all cats are animals.\""), 
    me("In fact, the statement of theorem-i itself, (p : prop) -> p -> p, is a good example of a proposition.")]));

let q2 : dia = Chunk(seq([
    you("What does the colon mean?"),
    me("The colon signifies *type membership*. It means that p is a proposition, that is, that p is a member of type prop."),
    ]));

let s1 : dia = seq([
    me("Hello there!"), 
    you("Hello!"), 
    me("I'm M, your interactive tutor. My goal is to share with you a bit of the beauty of logic."),
    me("We will be conducting our lessons on the *Blackboard*. That's the panel above this dialogue box."),
    me("The Blackboard has special powers. It will give you feedback on the reasoning you type into it. It's like magic. You'll see."),
    me("Your first task is to prove this theorem. Let's break it down."),
    me("Line 2 begins with the name of the theorem: \"theorem-i\""),
    me("Then comes a semicolon, which separates the theorem from its statement."),
    me("Then comes the statement. I pronounce it \"for all propositions p, if p, then p.\""),
    alt([q1, you("")]),
    alt([q2, you("")]),
    me("Your proof of the statement will go between \"by\" and \"end\", where the purple question mark currently is."),
    ])

let errorchunk : dia = Loop(Chunk(seq([PlayerSaysEnv(S("explain_error")), me("This is an error"), you("")])));
let solvechunk : dia = Chunk(seq([Check(s => s.solved, you("I did it!")), me("Congrats!")]));
let mydia : dia = par([solvechunk, s1, errorchunk]);

let myinit() : mystate = (init, mydia, Loop(me("DONE.")));
