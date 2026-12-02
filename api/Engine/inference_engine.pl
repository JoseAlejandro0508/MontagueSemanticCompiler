%% ==========================================================================
%% MÓDULO 5: MOTOR DE INFERENCIA Y EVALUADOR DE MODELOS
%% ==========================================================================

:- module(inference_engine, [
    sat/2,
    extract_herbrand_model/2,
    reset_kb/0,
    get_kb_axioms/1,
    next_skolem_const/1,
    prove_by_tableau/3,
    check_consistency/2,
    check_entailment/3,
    assert_sentence_es/2,
    ask_question_es/2
]).

:- use_module(grammar_es).

% Predicados dinámicos para la Base de Conocimiento (KB) y Skolemización
:- dynamic kb_axiom/2.
:- dynamic skolem_counter/1.

skolem_counter(0).

reset_kb :-
    retractall(kb_axiom(_, _)),
    retractall(skolem_counter(_)),
    assertz(skolem_counter(0)).

get_kb_axioms(Axioms) :-
    findall(FOL, kb_axiom(_, FOL), Axioms).

next_skolem_const(SkConst) :-
    retract(skolem_counter(N)),
    N1 is N + 1,
    assertz(skolem_counter(N1)),
    format(atom(SkConst), 'c_sk~d', [N1]).

%! prove_by_tableau(+Premises, +Goal, -Trace) is semidet.
prove_by_tableau(Premises, Goal, Trace) :-
    maplist(wrap_true, Premises, TrueNodes),
    append(TrueNodes, [f(Goal)], InitAgenda),
    extract_domain_constants([Goal|Premises], InitDom),
    (InitDom = [] -> Dom = [c_0] ; Dom = InitDom),
    close_tableau(InitAgenda, [], Dom, [], 15, Trace), !.

%! check_consistency(+Formulas, -Status) is det.
check_consistency(Formulas, Status) :-
    maplist(wrap_true, Formulas, InitAgenda),
    extract_domain_constants(Formulas, InitDom),
    (InitDom = [] -> Dom = [c_0] ; Dom = InitDom),
    (   close_tableau(InitAgenda, [], Dom, [], 15, Trace)
    ->  Status = inconsistent(Trace)
    ;   Status = consistent
    ).

%! check_entailment(+Premises, +Hypothesis, -Result) is det.
check_entailment(Premises, Hypothesis, Result) :-
    (   prove_by_tableau(Premises, Hypothesis, Trace)
    ->  Result = entailed(Trace)
    ;   prove_by_tableau(Premises, neg(Hypothesis), Trace)
    ->  Result = contradicted(Trace)
    ;   Result = contingent
    ).

wrap_true(F, t(F)).

extract_domain_constants(Formulas, Constants) :-
    findall(C, (member(F, Formulas), sub_constant(F, C)), Raw),
    sort(Raw, Constants).

sub_constant(Var, _) :- var(Var), !, fail.
sub_constant(Atom, Atom) :-
    atom(Atom),
    \+ member(Atom, [true, false]), !.
sub_constant(Term, Const) :-
    compound(Term),
    Term =.. [Functor | Args],
    (   member(Functor, [forall, exists, lam, and, or, imp, neg, query])
    ->  member(Arg, Args), sub_constant(Arg, Const)
    ;   member(Arg, Args),
        (atom(Arg) -> Const = Arg ; sub_constant(Arg, Const))
    ).

% --- Motor de Cierre de Ramas del Tableau ---
close_tableau(_Agenda, Literals, _Dom, _UnivUsed, _Depth, close(L)) :-
    member(t(L), Literals),
    member(f(L), Literals), !.

close_tableau(Agenda, Literals, _Dom, _UnivUsed, _Depth, close(L)) :-
    member(t(L), Agenda),
    member(f(L), Literals), !.
close_tableau(Agenda, Literals, _Dom, _UnivUsed, _Depth, close(L)) :-
    member(f(L), Agenda),
    member(t(L), Literals), !.

close_tableau(Agenda, _Literals, _Dom, _UnivUsed, _Depth, close(A)) :-
    member(t(A), Agenda),
    member(f(B), Agenda),
    A =@= B, !.

% Reglas Alfa (Conjunción verdadera, Implicación falsa, Negación...)
close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, step(RuleName, SubTrace)) :-
    select_alpha(Agenda, _Node, RestAgenda, NewNodes, RuleName), !,
    append(NewNodes, RestAgenda, NextAgenda),
    close_tableau(NextAgenda, Literals, Dom, UnivUsed, Depth, SubTrace).

% Reglas Delta (Existencial verdadero / Universal falso -> Constante de Skolem fresca)
close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, step(delta(SkConst, InstF), SubTrace)) :-
    select_delta(Agenda, Node, RestAgenda), !,
    next_skolem_const(SkConst),
    instantiate_delta(Node, SkConst, InstF),
    append(Dom, [SkConst], NewDom),
    close_tableau([InstF | RestAgenda], Literals, NewDom, UnivUsed, Depth, SubTrace).

% Literales atómicos pasan al almacén de literales de la rama
close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, SubTrace) :-
    select(Node, Agenda, RestAgenda),
    is_literal_node(Node), !,
    close_tableau(RestAgenda, [Node | Literals], Dom, UnivUsed, Depth, SubTrace).

% Reglas Beta (Bifurcación en dos subramas que deben cerrarse ambas)
close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, branch(RuleName, TraceLeft, TraceRight)) :-
    select_beta(Agenda, _Node, RestAgenda, LeftNodes, RightNodes, RuleName), !,
    append(LeftNodes, RestAgenda, AgendaLeft),
    append(RightNodes, RestAgenda, AgendaRight),
    close_tableau(AgendaLeft, Literals, Dom, UnivUsed, Depth, TraceLeft),
    close_tableau(AgendaRight, Literals, Dom, UnivUsed, Depth, TraceRight).

% Reglas Gamma (Instanciación universal justa en round-robin sobre constantes activas)
close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, step(gamma(Const, InstNode), SubTrace)) :-
    Depth > 0,
    select(Node, Agenda, RestAgenda),
    is_gamma_node(Node),
    member(Const, Dom),
    \+ already_used_gamma(Node, Const, UnivUsed), !,
    instantiate_gamma(Node, Const, InstNode),
    Depth1 is Depth - 1,
    append(RestAgenda, [Node], RotatedAgenda),
    close_tableau([InstNode | RotatedAgenda], Literals, Dom, [used(Node, Const) | UnivUsed], Depth1, SubTrace).

already_used_gamma(Node, Const, UnivUsed) :-
    member(used(U, C), UnivUsed),
    C == Const,
    U =@= Node, !.

select_alpha(Agenda, Node, Rest, NewNodes, Rule) :-
    select(Node, Agenda, Rest),
    alpha_rule(Node, NewNodes, Rule), !.

alpha_rule(t(and(A, B)), [t(A), t(B)], alpha_and_t).
alpha_rule(f(or(A, B)),  [f(A), f(B)], alpha_or_f).
alpha_rule(f(imp(A, B)), [t(A), f(B)], alpha_imp_f).
alpha_rule(t(neg(A)),    [f(A)],       alpha_neg_t).
alpha_rule(f(neg(A)),    [t(A)],       alpha_neg_f).

select_beta(Agenda, Node, Rest, Left, Right, Rule) :-
    select(Node, Agenda, Rest),
    beta_rule(Node, Left, Right, Rule), !.

beta_rule(f(and(A, B)), [f(A)], [f(B)], beta_and_f).
beta_rule(t(or(A, B)),  [t(A)], [t(B)], beta_or_t).
beta_rule(t(imp(A, B)), [f(A)], [t(B)], beta_imp_t).

select_delta(Agenda, Node, Rest) :-
    select(Node, Agenda, Rest),
    is_delta_node(Node), !.

is_delta_node(t(exists(_, _))).
is_delta_node(f(forall(_, _))).

instantiate_delta(t(exists(X, Body)), SkConst, t(BodyCopy)) :-
    copy_term(exists(X, Body), exists(SkConst, BodyCopy)).
instantiate_delta(f(forall(X, Body)), SkConst, f(BodyCopy)) :-
    copy_term(forall(X, Body), forall(SkConst, BodyCopy)).

is_gamma_node(t(forall(_, _))).
is_gamma_node(f(exists(_, _))).

instantiate_gamma(t(forall(X, Body)), Const, t(BodyCopy)) :-
    copy_term(forall(X, Body), forall(Const, BodyCopy)).
instantiate_gamma(f(exists(X, Body)), Const, f(BodyCopy)) :-
    copy_term(exists(X, Body), exists(Const, BodyCopy)).

is_literal_node(t(F)) :- is_atomic_formula(F).
is_literal_node(f(F)) :- is_atomic_formula(F).

is_atomic_formula(F) :-
    nonvar(F),
    F =.. [Functor | _],
    \+ member(Functor, [and, or, imp, neg, forall, exists, lam, @]).

% --- Evaluador Semántico Tarskiano sat/2 ---
sat(model(Dom, Facts), forall(X, Body)) :- !,
    forall(member(Entity, Dom),
           (copy_term(forall(X, Body), forall(Entity, InstBody)),
            sat(model(Dom, Facts), InstBody))).

sat(model(Dom, Facts), exists(X, Body)) :- !,
    member(Entity, Dom),
    copy_term(exists(X, Body), exists(Entity, InstBody)),
    sat(model(Dom, Facts), InstBody), !.

sat(Model, and(A, B)) :- !, sat(Model, A), sat(Model, B).
sat(Model, or(A, B))  :- !, (sat(Model, A) ; sat(Model, B)), !.
sat(Model, imp(A, B)) :- !, (sat(Model, A) -> sat(Model, B) ; true).
sat(Model, neg(A))    :- !, \+ sat(Model, A).
sat(model(_Dom, Facts), AtomicGoal) :-
    member(AtomicGoal, Facts), !.

% --- Extracción de Modelo de Herbrand desde Rama Abierta del Tableau ---
extract_herbrand_model(Premises, model(CleanDom, TrueAtoms)) :-
    maplist(wrap_true, Premises, InitAgenda),
    extract_domain_constants(Premises, InitDom),
    (InitDom = [] -> Dom = [c_0] ; Dom = InitDom),
    open_branch(InitAgenda, [], Dom, [], 15, FinalLiterals, FinalDom), !,
    findall(Atom, member(t(Atom), FinalLiterals), RawAtoms),
    sort(RawAtoms, TrueAtoms),
    sort(FinalDom, CleanDom).

open_branch(Agenda, Literals, _Dom, _UnivUsed, _Depth, _, _) :-
    (   member(t(L), Literals), member(f(L), Literals)
    ;   member(t(L), Agenda),   member(f(L), Literals)
    ;   member(f(L), Agenda),   member(t(L), Literals)
    ;   member(t(A), Agenda),   member(f(B), Agenda), A =@= B
    ), !, fail.

open_branch(Agenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom) :-
    select_alpha(Agenda, _Node, Rest, NewNodes, _Rule), !,
    append(NewNodes, Rest, NextAgenda),
    open_branch(NextAgenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom).

open_branch(Agenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom) :-
    select_delta(Agenda, Node, Rest), !,
    next_skolem_const(SkConst),
    instantiate_delta(Node, SkConst, InstF),
    append(Dom, [SkConst], NewDom),
    open_branch([InstF | Rest], Literals, NewDom, UnivUsed, Depth, FinalLits, FinalDom).

open_branch(Agenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom) :-
    select(Node, Agenda, Rest),
    is_literal_node(Node), !,
    open_branch(Rest, [Node | Literals], Dom, UnivUsed, Depth, FinalLits, FinalDom).

open_branch(Agenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom) :-
    select_beta(Agenda, _Node, Rest, Left, Right, _Rule), !,
    (   append(Left, Rest, NextAgenda)
    ;   append(Right, Rest, NextAgenda)
    ),
    open_branch(NextAgenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom).

open_branch(Agenda, Literals, Dom, UnivUsed, Depth, FinalLits, FinalDom) :-
    Depth > 0,
    select(Node, Agenda, RestAgenda),
    is_gamma_node(Node),
    member(Const, Dom),
    \+ already_used_gamma(Node, Const, UnivUsed), !,
    instantiate_gamma(Node, Const, InstNode),
    Depth1 is Depth - 1,
    append(RestAgenda, [Node], RotatedAgenda),
    open_branch([InstNode | RotatedAgenda], Literals, Dom, [used(Node, Const) | UnivUsed], Depth1, FinalLits, FinalDom).

open_branch(_Agenda, Literals, Dom, _UnivUsed, _Depth, Literals, Dom).

% --- Gestión de Premisas, Consultas y REPL Interactivo ---
assert_sentence_es(Text, Report) :-
    (   parse_sentence(Text, Tree, RawLambda, Readings),
        Readings = [PrimaryFOL | _]
    ->  get_kb_axioms(CurrentAxioms),
        append(CurrentAxioms, [PrimaryFOL], CandidateKB),
        check_consistency(CandidateKB, ConsistencyStatus),
        (   ConsistencyStatus = consistent
        ->  assertz(kb_axiom(Text, PrimaryFOL)),
            extract_herbrand_model(CandidateKB, Model),
            Report = accepted(Tree, RawLambda, Readings, PrimaryFOL, Model)
        ;   ConsistencyStatus = inconsistent(RefutationTrace),
            Report = rejected_contradiction(Tree, PrimaryFOL, RefutationTrace)
        )
    ;   Report = parse_error(Text)
    ).

ask_question_es(QuestionText, Answers) :-
    parse_question(QuestionText, _Tree, query(X, GoalBody)),
    get_kb_axioms(Axioms),
    extract_domain_constants(Axioms, CandidateEntities),
    findall(Entity-ProofTrace,
        (   member(Entity, CandidateEntities),
            \+ sub_atom(Entity, 0, _, _, 'c_sk'),
            copy_term(query(X, GoalBody), query(Entity, InstGoal)),
            prove_by_tableau(Axioms, InstGoal, ProofTrace)
        ),
        Answers).
