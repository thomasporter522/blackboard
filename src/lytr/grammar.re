open Language

module type Grammar = {
    type form_state;
    type form;

    type abstraction_error_kind = 
        | MissingLeftChild
        | MissingRightChild
        | MissingInnerChild
        | ExtraneousChild

    type abstraction_error = {
        kind : abstraction_error_kind, 
        range : (int, int)
    }

    let is_whitespace_character : char => bool;
    let max_delimiter_length : int;
    let is_delimiter : string => bool;
    let is_identifier_char : (bool, char) => bool;

    let initial_form_state : token => Option.t(form_state);
    let match_form_state : (form_state, token) => Option.t(form_state);
    type finalize_result = 
        | Success(form)
        | Failure(unit => list(string))
    let finalize_form_state : form_state => finalize_result;
    let white_form : Option.t(form);
    let left_tip : form => tip;
    let right_tip : form => tip;

    let abstract_term : (form, list(token), abstract_left_child, list(abstract_span), abstract_right_child, (int, int)) => (abstract_term, list(abstraction_error)) ;
}

module GrammarOfLanguage = (L : Language) : Grammar => {

    type abstraction_error_kind = 
        | MissingLeftChild
        | MissingRightChild
        | MissingInnerChild
        | ExtraneousChild

    type abstraction_error = {
        kind : abstraction_error_kind, 
        range : (int, int)
    }

    let is_whitespace_character(c : char) : bool = L.is_whitespace_character(c);

    module StringSet = Set.Make(String)
    let delimiters_of_form(s : StringSet.t, f : L.form) : StringSet.t = {
        List.fold_left((ss, s) => StringSet.add(s, ss), s, f.delim_set)
    }

    let delimiters_of_forms(forms : list(L.form)) : StringSet.t = 
        List.fold_left(delimiters_of_form, StringSet.empty, forms)

    let delimiters = delimiters_of_forms(L.forms);

    let max_delimiter_length = {
        let update_max(s : string, max_so_far : int) = max(String.length(s), max_so_far);
        StringSet.fold(update_max, delimiters, -1);
    }

    let is_delimiter(s : string) = StringSet.mem(s, delimiters);

    let is_identifier_char(is_start : bool, c : char) : bool = L.is_identifier_char(is_start, c);

    type possible_state = {
        form : L.form, 
        delims : list(token)
    };

    type form_state = 
        | Delim(list(possible_state))
        | Ident(string);

    type form = 
        | Mixfix(form_of) // form index
        | Ident(string)
        | White; 

    
    // could be made more performant with a dictionary
    let initial_form_state(t : token) : Option.t(form_state) = {
        let correct_head(form : L.form) = {
            if(form.delimiters.init(t)) Some({form, delims: [t]}) else None
        };
        let possibilities = List.filter_map(o => o, List.map(correct_head, L.forms));
        if (possibilities != []) { Some(Delim(possibilities)) } 
        else if (t.kind == Identifier) { Some(Ident(t.s)) }
        else { None }
    }
    let match_form_state(ms : form_state, t : token) : Option.t(form_state) = {
        let match_possibility(p : possible_state) : Option.t(possible_state) = {
            switch(p.form.delimiters.next(p.delims, t)) {
            | AcceptWithChild
            | AcceptWithoutChild => Some({...p, delims: p.delims @ [t]})
            | Reject => None 
            }
        };
        switch(ms) {
        | Ident(_) => None 
        | Delim(ps) => 
            let possibilities = List.filter_map(match_possibility, ps);
            if (possibilities == []) { None } else { Some(Delim(possibilities)) }
        }
    }

    type finalize_result = 
        | Success(form)
        | Failure(unit => list(string))

    let finalize_form_state(ms : form_state) : finalize_result = {
        let match_possibility(p : possible_state) : Option.t(form) = {
            switch(p.form.delimiters.final(p.delims)) {
            | Ok => Some(Mixfix(p.form))
            | Needs(_) => None
            }
        };
        let get_completions(ps : list(possible_state), _ : unit) : list(string) = {
            if(ps == []) { failwith("impossible get_completions") } else {
                let p = List.hd(ps);
                switch(p.form.delimiters.final(p.delims)) {
                | Ok => failwith("impossible")
                | Needs(cs) => cs
                }
            }
        };
        switch(ms) {
        | Ident(s) => Success(Ident(s)) 
        | Delim(ps) => 
            let possibilities = List.filter_map(match_possibility, ps);
            switch(possibilities) {
            | [] => Failure(get_completions(ps))
            | [p, ..._] => Success(p) // picks the first one, if ambiguous
            }
        }
    }

    let white_form : Option.t(form) = if (L.white_precs == None) { None } else { Some(White) };
    let left_tip(ms : form) : tip = switch(ms) {
        | Mixfix(mf) => mf.left_tip
        | Ident(_) => Uninterested
        | White => Precedence(Need,fst(Option.get(L.white_precs)))
    }
    let right_tip(ms : form) : tip = switch(ms) {
        | Mixfix(mf) => mf.right_tip
        | Ident(_) => Uninterested
        | White => Precedence(Need,snd(Option.get(L.white_precs)))
    }

    let needs_outer_children(f : form) : (bool, bool) = {
        let h(t : tip) : bool = switch(t) {
            | Precedence(Need, _) => true 
            | _ => false 
        };
        switch(f) {
        | White => (true, true)
        | Ident(_) => (false, false)
        | Mixfix(mf) => (h(mf.left_tip), h(mf.right_tip))
        }
    }

    let rec needs_inner_children_mixfix(f : form_of, acc, ds, i : int) : bool = {
        if(i == 0) {switch(f.delimiters.next(acc, List.hd(ds))){
        | AcceptWithChild => true 
        | AcceptWithoutChild => false 
        | _ => failwith("impossible")
        }} else {
            switch(ds) {
            | [d, ...tl] => needs_inner_children_mixfix(f, acc @ [d], tl, i-1)
            | [] => failwith("impossible")
            }
        }
    }

    let needs_inner_children(f : form, ds,  i : int) : bool = switch(f, ds) {
        | (Mixfix(mf), [d, ... ds]) => needs_inner_children_mixfix(mf, [d], ds, i)
        | _ => failwith("impossible: needs_inner_children")
    }

    let abstract_term(f : form, ds : list(token), lc : abstract_left_child, ats : list(abstract_span), rc : abstract_right_child, range: (int, int)) : (abstract_term, list(abstraction_error)) = {
        switch(f) {
        | Ident(s) => (Atom(Ident(s), range), [])
        | _ => {
            let (b1, b2) = needs_outer_children(f);
            let (lc', rs1) = switch(lc) {
                | None => b1 ? (Some((Atom(Hole, (fst(range), fst(range))), [])), [{kind: MissingLeftChild, range: (fst(range), fst(range))}]) : (None, [])
                | Some(_) => (lc, [])
            };
            let (rc', rs2) = switch(rc) {
                | None => b2 ? (Some(([], Atom(Hole, (snd(range), snd(range))))), [{kind: MissingRightChild, range: (snd(range), snd(range))}]) : (None, [])
                | Some(_) => (rc, [])
            };
            let (ats', rs3, _) = List.fold_left({
                ((acc_ats, acc_rs, i), at) => {
                    switch(at, needs_inner_children(f, ds, i)) {
                    | (Empty(ss, r), true) => (acc_ats @ [Single(ss, Atom(Hole, r), [], r)], [{kind: MissingInnerChild, range: r}] @ acc_rs, i+1)
                    | (Single(_, _, _, r), false) => (acc_ats @ [at], [{kind: ExtraneousChild, range: r}] @ acc_rs, i+1)
                    | (Multiple(_, _, r), false) => (acc_ats @ [at], [{kind: ExtraneousChild, range: r}] @ acc_rs, i+1)
                    | _ => (acc_ats @ [at], acc_rs, i+1)
                    }
                }
            }, ([], [], 0), ats);
            let term : abstract_term = switch(f) {
                | Ident(_) => failwith("impossible")
                | White => switch(lc', rc') {
                    | (Some((lc'', ss)), Some(([], rc''))) => L.white_builder(lc'', ss, rc'')
                    | _ => failwith("impossible")
                }
                | Mixfix(mf) => mf.builder(lc', ats', rc', range)
            };
            (term, rs1 @ rs2 @ rs3);
            }
        }
    }
}