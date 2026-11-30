%% ============================================================================
%% MÓDULO 5: inference_engine.pl
%% Motor de Inferencia Lógica y Verificación de Modelos:
%% 1. Demostrador automático de teoremas en Lógica de Primer Orden mediante
%%    Tableaux Semánticos Analíticos (con Skolemización dinámica y unificación).
%% 2. Evaluador semántico Tarskiano (sat/2) sobre modelos finitos construidos.
%% 3. Gestor de Base de Conocimiento (KB) con auditoría de consistencia,
%%    detección de contradicciones con traza de refutación y Question Answering.
%% 4. Batería de pruebas unitarias con library(plunit).
%% ============================================================================

:- module(inference_engine, [
    reset_kb/0,
    get_kb_axioms/1,
    assert_sentence_es/2,
    ask_question_es/2,
    check_entailment/2,
    check_consistency/2,
    prove_by_tableau/3,
    sat/2,
    extract_herbrand_model/2,
    run_demo/0,
    print_report/1
]).

:- use_module(tokenizer).
:- use_module(lambda_engine).
:- use_module(cooper_storage).
:- use_module(lexicon_es).
:- use_module(grammar_es).

:- dynamic kb_axiom/2.
:- dynamic skolem_counter/1.

skolem_counter(0).

%! reset_kb is det.
%  Limpia la base de conocimiento formal y reinicia el contador de constantes de Skolem.
reset_kb :-
    retractall(kb_axiom(_, _)),
    retractall(skolem_counter(_)),
    assertz(skolem_counter(0)).

%! get_kb_axioms(-Axioms) is det.
%  Devuelve la lista de fórmulas FOL actualmente aceptadas en la base de conocimiento.
get_kb_axioms(Axioms) :-
    findall(FOL, kb_axiom(_, FOL), Axioms).

next_skolem_const(SkConst) :-
    retract(skolem_counter(N)),
    N1 is N + 1,
    assertz(skolem_counter(N1)),
    format(atom(SkConst), 'c_sk~d', [N1]).

% ============================================================================
% DEMOSTRADOR POR TABLEAUX SEMÁNTICOS DE PRIMER ORDEN
% ============================================================================

%! prove_by_tableau(+Premises, +Goal, -Trace) is semidet.
prove_by_tableau(Premises, Goal, Trace) :-
    maplist(wrap_true, Premises, TrueNodes),
    append(TrueNodes, [f(Goal)], InitAgenda),
    extract_domain_constants([Goal|Premises], InitDom),
    (InitDom = [] -> Dom = [c_0] ; Dom = InitDom),
    close_tableau(InitAgenda, [], Dom, [], 15, Trace), !.

%! check_consistency(+Formulas, -ConflictTrace) is det.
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

% --- Motor recursivo de Tableaux ---
close_tableau(_Agenda, Literals, _Dom, _UnivUsed, _Depth, close(L)) :-
    member(t(L), Literals),
    member(f(L), Literals), !.

close_tableau(Agenda, Literals, _Dom, _UnivUsed, _Depth, close(L)) :-
    member(t(L), Agenda),
    member(f(L), Literals), !.
close_tableau(Agenda, Literals, _Dom, _UnivUsed, _Depth, close(L)) :-
    member(f(L), Agenda),
    member(t(L), Literals), !.

close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, step(RuleName, SubTrace)) :-
    select_alpha(Agenda, _Node, RestAgenda, NewNodes, RuleName), !,
    append(NewNodes, RestAgenda, NextAgenda),
    close_tableau(NextAgenda, Literals, Dom, UnivUsed, Depth, SubTrace).

close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, step(delta(SkConst, InstF), SubTrace)) :-
    select_delta(Agenda, Node, RestAgenda), !,
    next_skolem_const(SkConst),
    instantiate_delta(Node, SkConst, InstF),
    append(Dom, [SkConst], NewDom),
    close_tableau([InstF | RestAgenda], Literals, NewDom, UnivUsed, Depth, SubTrace).

close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, SubTrace) :-
    select(Node, Agenda, RestAgenda),
    is_literal_node(Node), !,
    close_tableau(RestAgenda, [Node | Literals], Dom, UnivUsed, Depth, SubTrace).

close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, branch(RuleName, TraceLeft, TraceRight)) :-
    select_beta(Agenda, _Node, RestAgenda, LeftNodes, RightNodes, RuleName), !,
    append(LeftNodes, RestAgenda, AgendaLeft),
    append(RightNodes, RestAgenda, AgendaRight),
    close_tableau(AgendaLeft, Literals, Dom, UnivUsed, Depth, TraceLeft),
    close_tableau(AgendaRight, Literals, Dom, UnivUsed, Depth, TraceRight).

close_tableau(Agenda, Literals, Dom, UnivUsed, Depth, step(gamma(Const, InstNode), SubTrace)) :-
    Depth > 0,
    member(Node, Agenda),
    is_gamma_node(Node),
    member(Const, Dom),
    \+ member(used(Node, Const), UnivUsed), !,
    instantiate_gamma(Node, Const, InstNode),
    Depth1 is Depth - 1,
    close_tableau([InstNode | Agenda], Literals, Dom, [used(Node, Const) | UnivUsed], Depth1, SubTrace).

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

% ============================================================================
% EVALUADOR SEMÁNTICO TARSKIANO (sat/2) Y MODELOS DE HERBRAND
% ============================================================================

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
    member(Node, Agenda),
    is_gamma_node(Node),
    member(Const, Dom),
    \+ member(used(Node, Const), UnivUsed), !,
    instantiate_gamma(Node, Const, InstNode),
    Depth1 is Depth - 1,
    open_branch([InstNode | Agenda], Literals, Dom, [used(Node, Const) | UnivUsed], Depth1, FinalLits, FinalDom).

open_branch(_Agenda, Literals, Dom, _UnivUsed, _Depth, Literals, Dom).

% ============================================================================
% INTERFAZ DE ALTO NIVEL: INGRESO DE PREMISAS Y CONSULTAS EN ESPAÑOL
% ============================================================================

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

% ============================================================================
% DEMOSTRACIÓN INTERACTIVA AUTOMÁTICA (CASO DE USO DE LA PROPUESTA)
% ============================================================================

run_demo :-
    reset_kb,
    writeln('========================================================================'),
    writeln(' COMPILADOR SEMÁNTICO E INFERENCIADOR LÓGICO (GRAMÁTICA DE MONTAGUE)'),
    writeln('========================================================================'),
    nl,
    P1 = "Todo investigador que programa demuestra un teorema",
    format('1. Ingresando Premisa 1: "~s"~n', [P1]),
    assert_sentence_es(P1, Rep1),
    print_report(Rep1),
    nl,
    P2 = "Turing es un investigador que programa",
    format('2. Ingresando Premisa 2: "~s"~n', [P2]),
    assert_sentence_es(P2, Rep2),
    print_report(Rep2),
    nl,
    Amb = "Todo investigador demuestra un teorema",
    format('3. Análisis de Ambigüedad de Alcance (Cooper Storage): "~s"~n', [Amb]),
    parse_sentence(Amb, _, _, AmbReadings),
    forall(nth1(Idx, AmbReadings, R),
           (pretty_fol(R, RStr),
            format('   Lectura ~d: ~s  -->  ~q~n', [Idx, RStr, R]))),
    nl,
    Q1 = "¿Quién demuestra un teorema?",
    format('4. Consulta en Lenguaje Natural: "~s"~n', [Q1]),
    ask_question_es(Q1, AnsList),
    forall(member(Ent-Trace, AnsList),
           (format('   -> Respuesta deducida: ~w~n', [Ent]),
            format('   -> Traza de demostración por Tableau: ~q~n', [Trace]))),
    nl,
    C1 = "Ningún investigador demuestra un teorema",
    format('5. Auditoría de Contradicción al ingresar: "~s"~n', [C1]),
    assert_sentence_es(C1, Rep3),
    print_report(Rep3),
    writeln('========================================================================').

print_report(accepted(Tree, _RawLambda, _Readings, ChosenFOL, Model)) :-
    pretty_fol(ChosenFOL, PrettyStr),
    format('   [ACEPTADA EN KB]~n', []),
    format('   - Árbol Sintáctico : ~q~n', [Tree]),
    format('   - Fórmula FOL      : ~s~n', [PrettyStr]),
    format('   - Término Prolog   : ~q~n', [ChosenFOL]),
    format('   - Modelo Tarskiano : ~q~n', [Model]),
    (   sat(Model, ChosenFOL)
    ->  format('   - Verificación sat/2: VERDADERO en el modelo actual~n', [])
    ;   format('   - Verificación sat/2: FALSO~n', [])
    ).

print_report(rejected_contradiction(Tree, ContradictingFOL, RefutationTrace)) :-
    pretty_fol(ContradictingFOL, PrettyStr),
    format('   [RECHAZADA POR CONTRADICCIÓN LÓGICA]~n', []),
    format('   - Árbol Sintáctico : ~q~n', [Tree]),
    format('   - Fórmula en conflicto: ~s (~q)~n', [PrettyStr, ContradictingFOL]),
    format('   - Traza de Refutación Matemática (Tableau Cerrado):~n     ~q~n', [RefutationTrace]).

% ============================================================================
% BATERÍA DE PRUEBAS UNITARIAS CON LIBRARY(PLUNIT)
% ============================================================================

:- begin_tests(montague_compiler).

test(tokenizer_normalization) :-
    tokenize_es("¿Quién demuestra un teorema?", Tokens),
    assertion(Tokens == [quien, demuestra, un, teorema]).

test(lambda_beta_reduction) :-
    Expr = lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))
           @ lam(Y, investigador(Y))
           @ lam(Z, programa(Z)),
    beta_normalize(Expr, Norm),
    assertion(alpha_equiv(Norm, forall(A, imp(investigador(A), programa(A))))).

test(cooper_storage_two_scopes) :-
    parse_sentence("Todo investigador demuestra un teorema", _Tree, _Raw, Readings),
    length(Readings, 2),
    Readings = [Surface, Inverse],
    assertion(alpha_equiv(Surface,
        forall(X, imp(investigador(X), exists(Y, and(teorema(Y), demuestra(X, Y))))))),
    assertion(alpha_equiv(Inverse,
        exists(Y, and(teorema(Y), forall(X, imp(investigador(X), demuestra(X, Y))))))).

test(use_case_deduction_and_contradiction) :-
    reset_kb,
    assert_sentence_es("Todo investigador que programa demuestra un teorema", R1),
    assertion(R1 = accepted(_, _, _, _, _)),
    assert_sentence_es("Turing es un investigador que programa", R2),
    assertion(R2 = accepted(_, _, _, _, _)),
    ask_question_es("¿Quién demuestra un teorema?", Answers),
    assertion(member(turing-_, Answers)),
    assert_sentence_es("Ningún investigador demuestra un teorema", R3),
    assertion(R3 = rejected_contradiction(_, _, _)).

:- end_tests(montague_compiler).
