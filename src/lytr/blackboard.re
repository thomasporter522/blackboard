open Language
open Grammar
open Parser 

module BlackboardLanguage : Language = {

    type form = form_of;
    
    let is_whitespace_character(c : char) = {
        (c == ' ' || c == '\n' || c == '\t')
    }

    let is_alpha(c : char) = Str.string_match(Str.regexp("[a-z]\|[A-Z]"), String.make(1, c), 0)
    let is_num(c : char) = Str.string_match(Str.regexp("[0-9]"), String.make(1, c), 0)

    let is_identifier_char (is_start : bool, c : char) : bool = {
        is_start ? is_alpha(c) : (is_alpha(c) || is_num(c) || c == '-')
    }

    // let old_mixfix_form_of_string(s : string, (arity, head)) : Option.t(form) = {
    //     let split = String.split_on_char('_', s);
    //     let (left_tip : tip, rest : list(string)) = switch(int_of_string_opt(List.hd(split))) {
    //         | Some(p1) => (Precedence(Need, Precedence(p1)), List.tl(split))
    //         | None => (Uninterested, split)
    //     };
    //     let check(h : string) = if(h == "") { failwith("bad language specification syntax: " ++ s) } else ();
    //     let rec middle_and_end(strings : list(string)) : (mixfix_interior, tip) = switch(strings) {
    //         | [] => failwith("bad language specification syntax")
    //         | [h] => 
    //             check(h);
    //             (Just(h), Uninterested)
    //         | [t1, t2] => switch(int_of_string_opt(t2)) {
    //             | Some(p2) => 
    //                 check(t1);
    //                 (Just(t1), Precedence(Need, Precedence(p2)))
    //             | None => {
    //                 check(t1);
    //                 check(t2);
    //                 (Child(t1, Just(t2)), Uninterested)
    //             }
    //         }
    //         | [h,...rest] => 
    //             let (form, right_tip) = middle_and_end(rest);
    //             check(h);
    //             (Child(h, form), right_tip)
    //     }
    //     let (interior, right_tip) = middle_and_end(rest);
    //     Some(Mixfix({left_tip, interior, right_tip, arity, head}))
    // }

    // let rec munch_int(s : string) : (string, string) = {
    //     let s0 = String.sub(s, 0, 1);
    //     switch(int_of_string_opt(s0)) {
    //     | Some(_) => 
    //         let (s1, s2) = munch_int(String.sub(s, 1, String.length(s)-1));
    //         (s0 ++ s1, s2)
    //     | None => 
    //         ("", s)
    //     }
    // }

    // let tail = s => String.sub(s, 1, String.length(s)-1);

    // let rec munch_delim(s : string) : Option.t((string, string, string)) = {
    //     if (s == "") None else {
    //         let s0 = String.sub(s, 0, 1);
    //         let s1 = tail(s);
    //         switch(s0) {
    //         | "" => None
    //         | "_" => Some(("", "_", s1))
    //         | "$" => Some(("", "$", s1))
    //         | _ => switch(munch_delim(s1)) {
    //             | Some((s1, s2, s3)) => Some((s0 ++ s1, s2, s3))
    //             | None => None
    //             }
    //         }
    //     }
    // }

    type continuation = 
        | WithChild(string, continuation)
        | WithoutChild(string, continuation)
        | End

    type delimiters = (string, continuation)

    let rec delim_set_of_continuation(c) = switch(c) {
        | WithChild(s, c)
        | WithoutChild(s, c) => [s] @ delim_set_of_continuation(c)
        | End => []
    }

    let delim_set_of_delimiters((s, c)) = [s] @ delim_set_of_continuation(c)

    let mixfix_form_of_string((left_tip, d : delimiters, right_tip, builder)) : Option.t(form) = {
        let rec next_token(i : int, c : continuation, t : token) = switch(c) {
            | WithChild(s, _) when i == 0 => t.s == s ? AcceptWithChild : Reject
            | WithoutChild(s, _) when i == 0 => t.s == s ? AcceptWithoutChild : Reject
            | WithChild(_, c) => next_token(i-1, c, t)
            | WithoutChild(_, c) => next_token(i-1, c, t)
            | End => Reject
        };
        let rec finalize(i : int, c : continuation) = switch(c) {
            | WithChild(_, _) when i == 0 => Needs(delim_set_of_continuation(c))
            | WithoutChild(_, _) when i == 0 => Needs(delim_set_of_continuation(c))
            | WithChild(_, c) => finalize(i-1, c)
            | WithoutChild(_, c) => finalize(i-1, c)
            | End => Ok
        };
        let delimiters : token_automaton = {
            init : t => t.s == fst(d),
            next : (ts, t) => next_token(List.length(ts)-1, snd(d), t),
            final : ts => finalize(List.length(ts)-1, snd(d))
        };
        let delim_set = delim_set_of_delimiters(d);
        Some({left_tip, delim_set, delimiters, right_tip, builder})
    }


    let repeater_form_of_string(s : string, builder) : Option.t(form) = {
        let split = String.split_on_char('_', s);
        let (left_tip : tip, rest : list(string)) = switch(int_of_string_opt(List.hd(split))) {
            | Some(p1) => (Precedence(Need, Precedence(p1)), List.tl(split))
            | None => (Uninterested, split)
        };
        let (delim, right_tip) = switch(rest) {
        | [d] => (d, Uninterested)
        | [d, p2] => (d, Precedence(Need, Precedence(int_of_string(p2))))
        | _ => failwith("incorrect formatting: repeater_form_of_string")
        };
        let delimiters : token_automaton = {
            init : t => t.s == delim,
            next : (_, t) => t.s == delim ? AcceptWithChild : Reject,
            final : _ => Ok
        };
        let delim_set = [delim];
        Some({left_tip, delimiters, right_tip, delim_set, builder})
    }

    let need(i) = Precedence(Need, Precedence(i))

    let infix_of(head, first, _, last, _) = {
        let (c1, ss1) = Option.get(first);
        let (ss2, c2) = Option.get(last);
        let r = (snd(range_of_some_lc(first)), fst(range_of_some_rc(last)));
        Infix(head, r, c1, ss1, ss2, c2)
    }

    let atom_of(head, _, _, _, r) = Atom(head,r);

    let atom_form(s: string, t: atom) : (tip, delimiters, tip, builder_type) = 
        (Uninterested, (s, End), Uninterested, atom_of(t));

    let prefix_form(s, p) : (tip, delimiters, tip, builder_type) = (Uninterested, (s, End), Precedence(Need, Precedence(0)), (
            (_, _, last, r) => {
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(range_of_some_rc(last)));
                Prefix(p, r', ss, rest)
            }));


    let mixfix_form_summaries : list((tip, delimiters, tip, builder_type)) = 
        [
        (Uninterested, ("(", WithChild(")", End)), Uninterested, (
            (_, m, _, r) => Parens(r, List.hd(m)))),
        (Uninterested, ("{", WithChild("}", End)), Uninterested, (
            (_, m, _, r) => Braces(r, List.hd(m)))),
        atom_form("?", Hole),
        atom_form("prop", Prop),
        atom_form("type", Type),
        atom_form("check", Check),
        (need(30), ("=", End), need(31), (infix_of(Eq))),
        (need(30), ("&", End), need(31), (infix_of(And))),
        (need(28), ("|", End), need(29), (infix_of(Or))),
        (need(11), (":", End), need(10), (infix_of(Colon))),
        (need(11), (";", End), need(10), (infix_of(Semicolon))),
        (need(11), (":=", End), need(10), (infix_of(Assign))),
        (need(20), ("::", End), need(21), (infix_of(In))),
        (need(11), ("->", End), need(10), (infix_of(Arrow))),
        (need(30), ("@", End), need(31), (infix_of(At))),
        prefix_form("arrowintro", ArrowIntro),
        (need(11), (":", WithChild("valid", WithoutChild("by", End))), need(10), (
            (first, middle, last, r) => {
                let (t) = switch(middle) {
                | [t, _] => t
                | _ => failwith("missing args")
                };
                let (x, ss1) = Option.get(first);
                let (ss2, d) = Option.get(last);
                let r' = (fst(r), fst(range_of_some_rc(last)));
                ColonValid(r', x, ss1, t, ss2, d)
            })),
        (need(11), (";", WithChild("valid", WithoutChild("by", End))), need(10), (
            (first, middle, last, r) => {
                let (t) = switch(middle) {
                | [t, _] => t
                | _ => failwith("missing args")
                };
                let (x, ss1) = Option.get(first);
                let (ss2, d) = Option.get(last);
                let r' = (fst(r), fst(range_of_some_rc(last)));
                SemicolonValid(r', x, ss1, t, ss2, d)
            })),
        (Uninterested, ("given", WithChild(".", End)), need(0), (
            (_, middle, last, r) => {
                let ds = switch(middle) {
                | [ds] => ds
                | _ => failwith("given missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(range_of_some_rc(last)));
                Given(r', ds, ss, rest)
            })),
        (Uninterested, ("witness", WithChild(",", End)), need(0), (
            (_, middle, last, r) => {
                let (t) = switch(middle) {
                | [t] => t
                | _ => failwith("missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(range_of_some_rc(last)));
                Witness(r', t, ss, rest)
            })),
        (Uninterested, ("direct", WithChild(",", End)), need(0), (
            (_, middle, last, r) => {
                let (t) = switch(middle) {
                | [t] => t
                | _ => failwith("missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(range_of_some_rc(last)));
                Direct2(r', t, ss, rest)
            })),
        prefix_form("arrowintro", Direct1),
        (Uninterested, ("construct", WithChild("by", WithChild("end", End))), need(0), (
            (_, middle, last, r) => {
                let (sg, d) = switch(middle) {
                | [sg, d] => (sg, d)
                | _ => failwith("construction missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("construct"));
                Construct(r', sg, d, ss, rest)
            })),
        (Uninterested, ("prove", WithChild("by", WithChild("end", End))), need(0), (
            (_, middle, last, r) => {
                let (sg, d) = switch(middle) {
                | [sg, d] => (sg, d)
                | _ => failwith("prove missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("prove"));
                Prove(r', sg, d, ss, rest)
            })),
        (Uninterested, ("assume", WithChild("end", End)), need(0), (
            (_, middle, last, r) => {
                let sg = switch(middle) {
                | [sg] => sg                   
                | _ => failwith("assumption missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("assume"));
                Assume(r', sg, ss, rest)
            })),
        (Uninterested, ("claim", WithChild(";", WithChild("by", WithChild("end", End)))), need(0), (
            (_, middle, last, r) => {
                let (z, p, d) = switch(middle) {
                | [z, p, d] => (z, p, d)
                | _ => failwith("claim missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("claim"));
                Claim(r', z, p, d, ss, rest)
            })),
        (Uninterested, ("claim", WithChild("by", WithChild("end", End))), need(0), (
            (_, middle, last, r) => {
                let (p, d) = switch(middle) {
                | [p, d] => (p, d)
                | _ => failwith("claim missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("claim"));
                ClaimNoName(r', p, d, ss, rest)
            })),
        (Uninterested, ("claim", WithChild(";", WithChild("end", End))), need(0), (
            (_, middle, last, r) => {
                let (z, p) = switch(middle) {
                | [z, p] => (z, p)
                | _ => failwith("claim missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("claim"));
                ClaimNoBy(r', z, p, ss, rest)
            })),
        (Uninterested, ("claim", WithChild("end", End)), need(0), (
            (_, middle, last, r) => {
                let p = switch(middle) {
                | [p] => p
                | _ => failwith("claim missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("claim"));
                ClaimNoNameNoBy(r', p, ss, rest)
            })),
        (Uninterested, ("suffices", WithChild(";", WithChild("by", WithChild("end", End)))), need(0), (
            (_, middle, last, r) => {
                let (z, p, d) = switch(middle) {
                | [z, p, d] => (z, p, d)
                | _ => failwith("suffices missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("suffices"));
                Suffices(r', z, p, d, ss, rest)
            })),
        (Uninterested, ("suffices", WithChild("by", WithChild("end", End))), need(0), (
            (_, middle, last, r) => {
                let (p, d) = switch(middle) {
                | [p, d] => (p, d)
                | _ => failwith("suffices missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("suffices"));
                SufficesNoName(r', p, d, ss, rest)
            })),
        (Uninterested, ("suffices", WithChild(";", WithChild("end", End))), need(0), (
            (_, middle, last, r) => {
                let (z, p) = switch(middle) {
                | [z, p] => (z, p)
                | _ => failwith("suffices missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("suffices"));
                SufficesNoBy(r', z, p, ss, rest)
            })),
        (Uninterested, ("suffices", WithChild("end", End)), need(0), (
            (_, middle, last, r) => {
                let p = switch(middle) {
                | [p] => p
                | _ => failwith("suffices missing args")
                };
                let (ss, rest) = Option.get(last);
                let r' = (fst(r), fst(r) + String.length("suffices"));
                SufficesNoNameNoBy(r', p, ss, rest)
            })),
        ];
    let repeater_form_summaries = 
        [("5_,_6", (
            (first, middle, last, _) => {
                let (c1, ss1) = Option.get(first);
                let (ss2, c2) = Option.get(last);
                let r = (snd(range_of_some_lc(first)), fst(range_of_some_rc(last)));
                Commas(r, c1, ss1, middle, ss2, c2)
            }))];
    let ap_precs = (30, 31);

    let blank_form : form = {
        left_tip: Uninterested, 
        delim_set: ["_"],
        delimiters: {init : t => t.s == "_", next : (_, _) => Reject, final : _ => Ok},
        right_tip: Uninterested, 
        builder: (_, _, _, r) => Atom(Meta, r)}

    let forms : list(form) = 
        List.map(s => Option.get(mixfix_form_of_string(s)), mixfix_form_summaries)
        @ List.map(s => Option.get(repeater_form_of_string(fst(s), snd(s))), repeater_form_summaries)
        @ [blank_form]
;

    let white_precs : Option.t((precedence, precedence)) = 
        Some((Precedence(fst(ap_precs)), Precedence(snd(ap_precs))));

    let white_builder(lc : abstract_term, ss : list(secondary), rc : abstract_term) : abstract_term = {
        let r = (snd(whole_range(lc)), fst(whole_range(rc)));
        Ap(r, lc, ss, rc);
    }

}

module BlackboardGrammar = GrammarOfLanguage(BlackboardLanguage);

module BlackboardLexer = Lexer(BlackboardGrammar);
module BlackboardParser = Parser(BlackboardGrammar);

let lex_test(s : string) : BlackboardLexer.lex_info = {
    let (_, es) = BlackboardLexer.lex(s, 0);
    es
}

let parse(s : string, cursor_position : int) = {
    let (tokens, li) = BlackboardLexer.lex(s, cursor_position);
    let (a, pi) = BlackboardParser.parse(tokens);
    (li, pi, a)
}