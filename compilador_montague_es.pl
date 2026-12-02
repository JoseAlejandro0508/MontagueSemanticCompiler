:- encoding(utf8).
%% ============================================================================
%% COMPILADOR SEMÁNTICO E INFERENCIADOR LÓGICO PARA ESPAÑOL
%% Basado en Gramática de Montague, Cálculo Lambda Tipado, Cooper Storage
%% y Demostración Automática por Tableaux Semánticos Analíticos.
%%
%% Archivo Autocontenido para SWI-Prolog (8.x / 9.x)
%% Autor: Proyecto Académico de Lingüística Computacional y Lógica Formal
%%
%% EJECUCIÓN RÁPIDA EN SWI-PROLOG:
%%   ?- [compilador_montague_es].
%%   ?- run_demo.
%%   ?- run_tests.
%%   ?- repl_montague.
%% ============================================================================

:- use_module(library(dcg/basics)).
:- use_module(library(lists)).
:- use_module(library(apply)).
:- use_module(library(plunit)).

% Definición del operador infijo (@) de aplicación funcional en Cálculo Lambda
% Asociativo por la izquierda: (F @ A @ B) equivale a ((F @ A) @ B).
:- op(100, yfx, @).

% Predicados dinámicos para la Base de Conocimiento (KB) y Skolemización
:- dynamic kb_axiom/2.
:- dynamic skolem_counter/1.

skolem_counter(0).

%% ============================================================================
%% MÓDULO 1: TOKENIZER (tokenizer.pl)
%% Normalización léxica mediante library(dcg/basics).
%% Convierte cadenas en español a listas de átomos normalizados (sin signos
%% de puntuación ni tildes para evitar discrepancias ortográficas).
%% ============================================================================

%! tokenize_es(+Input, -Tokens) is det.
tokenize_es(Input, Tokens) :-
    string_codes(Input, RawCodes),
    maplist(normalize_code, RawCodes, NormCodes),
    phrase(token_list(Tokens), NormCodes), !.

normalize_code(C, Norm) :-
    char_code(Char, C),
    downcase_atom(Char, Lower),
    strip_accent(Lower, CleanChar),
    (   punctuation_char(CleanChar)
    ->  Norm = 32
    ;   char_code(CleanChar, Norm)
    ).

strip_accent('á', 'a') :- !.
strip_accent('é', 'e') :- !.
strip_accent('í', 'i') :- !.
strip_accent('ó', 'o') :- !.
strip_accent('ú', 'u') :- !.
strip_accent('ü', 'u') :- !.
strip_accent('Á', 'a') :- !.
strip_accent('É', 'e') :- !.
strip_accent('Í', 'i') :- !.
strip_accent('Ó', 'o') :- !.
strip_accent('Ú', 'u') :- !.
strip_accent('Ü', 'u') :- !.
strip_accent(C, C).

punctuation_char('¿').
punctuation_char('?').
punctuation_char('¡').
punctuation_char('!').
punctuation_char('.').
punctuation_char(',').
punctuation_char(';').
punctuation_char(':').
punctuation_char('"').
punctuation_char('\'').
punctuation_char('(').
punctuation_char(')').

token_list([Word|Words]) -->
    blanks,
    nonblanks(Codes),
    { Codes \= [], atom_codes(Word, Codes) },
    !,
    token_list(Words).
token_list([]) -->
    blanks.

%% ============================================================================
%% MÓDULO 2: MOTOR DE CÁLCULO LAMBDA (lambda_engine.pl)
%% Implementa beta-reducción de orden superior y sustitución libre de captura
%% que renombra únicamente variables ligadas sin desconectar variables libres.
%% ============================================================================

%! beta_normalize(+Expr, -NormalForm) is det.
%  Reduce recursivamente cualquier expresión con aplicaciones funcionales (@)
%  hasta alcanzar su forma normal beta.
beta_normalize(Var, Var) :-
    var(Var), !.

beta_normalize(Fun @ Arg, Result) :-
    !,
    beta_normalize(Fun, NFun),
    beta_normalize(Arg, NArg),
    (   nonvar(NFun), NFun = lam(X, Body)
    ->  subst_var(X, NArg, Body, SubstBody),
        beta_normalize(SubstBody, Result)
    ;   Result = (NFun @ NArg)
    ).

beta_normalize(Compound, NormalCompound) :-
    compound(Compound),
    !,
    Compound =.. [Functor | Args],
    maplist(beta_normalize, Args, NormalArgs),
    NormalCompound =.. [Functor | NormalArgs].

beta_normalize(Atom, Atom).

%! subst_var(+Var, +Val, +Term, -Result) is det.
%  Sustitución libre de captura: reemplaza Var por Val en Term renombrando
%  únicamente las variables ligadas (lam, forall, exists, query) y preservando
%  intactas todas las variables libres.
subst_var(Var, Val, Term, Result) :-
    subst_env([Var-Val], Term, Result).

alpha_rename_bound(Term, Renamed) :-
    subst_env([], Term, Renamed).

subst_env(Env, Term, Res) :-
    var(Term), !,
    (   lookup_var(Env, Term, Val)
    ->  alpha_rename_bound(Val, Res)
    ;   Res = Term
    ).
subst_env(Env, Binder, Res) :-
    compound(Binder),
    Binder =.. [B, V, Body],
    memberchk(B, [lam, forall, exists, query]),
    var(V), !,
    subst_env([V-VNew | Env], Body, NewBody),
    Res =.. [B, VNew, NewBody].
subst_env(Env, Compound, Res) :-
    compound(Compound), !,
    Compound =.. [F | Args],
    maplist(subst_env(Env), Args, NewArgs),
    Res =.. [F | NewArgs].
subst_env(_Env, Atom, Atom).

lookup_var([K-V | _], Var, V) :-
    K == Var, !.
lookup_var([_ | Rest], Var, V) :-
    lookup_var(Rest, Var, V).

%! alpha_equiv(+F1, +F2) is semidet.
%  Comprueba si dos fórmulas son idénticas salvo renombramiento de variables.
alpha_equiv(F1, F2) :-
    copy_term(F1, F1Copy),
    copy_term(F2, F2Copy),
    numbervars(F1Copy, 0, N),
    numbervars(F2Copy, 0, N),
    F1Copy == F2Copy.

%! pretty_fol(+Formula, -PrettyStr) is det.
%  Formatea una fórmula de Lógica de Primer Orden usando notación matemática
%  estándar (∀, ∃, →, ∧, ∨, ¬).
pretty_fol(Formula, PrettyStr) :-
    copy_term(Formula, Copy),
    bind_named_vars(Copy, ['x', 'y', 'z', 'u', 'v', 'w'], _),
    fol_to_str(Copy, PrettyStr).

bind_named_vars(V, Names, Names) :- var(V), !, V = '?'.
bind_named_vars(forall(X, Body), [N|Rest], Rem) :-
    var(X), !, X = N,
    bind_named_vars(Body, Rest, Rem).
bind_named_vars(exists(X, Body), [N|Rest], Rem) :-
    var(X), !, X = N,
    bind_named_vars(Body, Rest, Rem).
bind_named_vars(lam(X, Body), [N|Rest], Rem) :-
    var(X), !, X = N,
    bind_named_vars(Body, Rest, Rem).
bind_named_vars(Term, Names, Rem) :-
    compound(Term), !,
    Term =.. [_|Args],
    foldl(bind_named_vars, Args, Names, Rem).
bind_named_vars(_, Names, Names).

fol_to_str(forall(X, B), Str) :- !,
    fol_to_str(B, BStr),
    format(string(Str), "∀~w.(~s)", [X, BStr]).
fol_to_str(exists(X, B), Str) :- !,
    fol_to_str(B, BStr),
    format(string(Str), "∃~w.(~s)", [X, BStr]).
fol_to_str(lam(X, B), Str) :- !,
    fol_to_str(B, BStr),
    format(string(Str), "λ~w.(~s)", [X, BStr]).
fol_to_str(imp(A, B), Str) :- !,
    fol_to_str(A, AStr), fol_to_str(B, BStr),
    format(string(Str), "(~s → ~s)", [AStr, BStr]).
fol_to_str(and(A, B), Str) :- !,
    fol_to_str(A, AStr), fol_to_str(B, BStr),
    format(string(Str), "(~s ∧ ~s)", [AStr, BStr]).
fol_to_str(or(A, B), Str) :- !,
    fol_to_str(A, AStr), fol_to_str(B, BStr),
    format(string(Str), "(~s ∨ ~s)", [AStr, BStr]).
fol_to_str(neg(A), Str) :- !,
    fol_to_str(A, AStr),
    format(string(Str), "¬(~s)", [AStr]).
fol_to_str(Term, Str) :-
    term_string(Term, Str).

%% ============================================================================
%% MÓDULO 3: COOPER STORAGE (cooper_storage.pl)
%% Desambiguación de alcance cuantificacional mediante almacén no determinista.
%% Permite generar tanto la lectura superficial (∀∃) como la inversa (∃∀).
%% ============================================================================

%! store_quantifier(+NP_Sem, -PlaceholderSem, +InStore, -OutStore) is det.
%  Inserta un cuantificador generalizado q(Var, NP_Sem) al final del almacén
%  (conservando el orden superficial sujeto -> objeto) y deja en su posición
%  sintáctica un representante de tipo elevado lam(P, P @ Var).
store_quantifier(NP_Sem, lam(P, P @ X), Store, OutStore) :-
    append(Store, [q(X, NP_Sem)], OutStore).

%! discharge_store(+CoreFormula, +Store, -ScopedFOL) is nondet.
%  Extrae mediante select/3 los cuantificadores del almacén en todas las
%  permutaciones posibles, envolviendo la matriz proposicional y reduciendo.
discharge_store(CoreFormula, [], NormalFOL) :-
    beta_normalize(CoreFormula, NormalFOL).

discharge_store(CoreFormula, Store, ScopedFOL) :-
    Store \= [],
    select(q(X, QuantifierSem), Store, RemainingStore),
    discharge_store(CoreFormula, RemainingStore, InnerFOL),
    beta_normalize(QuantifierSem @ lam(X, InnerFOL), ScopedFOL).

%! all_scope_readings(+CoreFormula, +Store, -UniqueReadings) is det.
%  Obtiene todas las lecturas de alcance cuantificacional sin duplicados alfa.
all_scope_readings(CoreFormula, Store, UniqueReadings) :-
    findall(FOL, discharge_store(CoreFormula, Store, FOL), RawReadings),
    dedup_alpha(RawReadings, UniqueReadings).

dedup_alpha([], []).
dedup_alpha([F|Fs], [F|RestUnique]) :-
    exclude(alpha_equiv(F), Fs, Filtered),
    dedup_alpha(Filtered, RestUnique).

%% ============================================================================
%% MÓDULO 4A: LÉXICO DE MONTAGUE EN ESPAÑOL (lexicon_es.pl)
%% Asignación de tipos semánticos:
%% - Nombres propios: <<e,t>,t>
%% - Sustantivos comunes, adjetivos y verbos intransitivos: <e,t>
%% - Verbos transitivos: <<<e,t>,t>, <e,t>>
%% - Determinantes cuantificados: <<e,t>, <<e,t>, t>>
%% ============================================================================

% Nombres propios (Type-Raised <<e,t>,t>)
proper_noun(turing,      lam(P, P @ turing)).
proper_noun(godel,       lam(P, P @ godel)).
proper_noun(church,      lam(P, P @ church)).
proper_noun(lovelace,    lam(P, P @ lovelace)).
proper_noun(aristoteles, lam(P, P @ aristoteles)).

% Sustantivos comunes (<e,t>)
common_noun(investigador,   lam(X, investigador(X))).
common_noun(investigadora,  lam(X, investigador(X))).
common_noun(investigadores, lam(X, investigador(X))).
common_noun(teorema,        lam(X, teorema(X))).
common_noun(teoremas,       lam(X, teorema(X))).
common_noun(algoritmo,      lam(X, algoritmo(X))).
common_noun(computadora,    lam(X, computadora(X))).
common_noun(logico,         lam(X, logico(X))).
common_noun(humano,         lam(X, humano(X))).
common_noun(mortal,         lam(X, mortal(X))).

% Adjetivos intersectivos (<e,t>)
adjective(brillante, lam(X, brillante(X))).
adjective(formal,    lam(X, formal(X))).
adjective(complejo,  lam(X, complejo(X))).
adjective(mortal,    lam(X, mortal(X))).

% Verbos intransitivos (<e,t>)
intransitive_verb(programa,  lam(X, programa(X))).
intransitive_verb(razona,    lam(X, razona(X))).
intransitive_verb(investiga, lam(X, investiga(X))).
intransitive_verb(existe,    lam(X, existe(X))).

% Verbos transitivos (<<<e,t>,t>, <e,t>>)
transitive_verb(demuestra, lam(Q, lam(X, Q @ lam(Y, demuestra(X, Y))))).
transitive_verb(escribe,   lam(Q, lam(X, Q @ lam(Y, escribe(X, Y))))).
transitive_verb(resuelve,  lam(Q, lam(X, Q @ lam(Y, resuelve(X, Y))))).
transitive_verb(verifica,  lam(Q, lam(X, Q @ lam(Y, verifica(X, Y))))).
transitive_verb(admira,    lam(Q, lam(X, Q @ lam(Y, admira(X, Y))))).

% Determinantes cuantificados (<<e,t>, <<e,t>, t>>)
determiner(todo,    quant, lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))).
determiner(toda,    quant, lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))).
determiner(cada,    quant, lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))).
determiner(un,      quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(una,     quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(algun,   quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(alguna,  quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(ningun,  quant, lam(P, lam(Q, neg(exists(X, and(P @ X, Q @ X)))))).
determiner(ninguna, quant, lam(P, lam(Q, neg(exists(X, and(P @ X, Q @ X)))))).

% Pronombres interrogativos
interrogative_pronoun(quien, lam(P, query(X, P @ X))).
interrogative_pronoun(que,   lam(P, query(X, P @ X))).

%% ============================================================================
%% MÓDULO 4B: GRAMÁTICA DCG DEL ESPAÑOL (grammar_es.pl)
%% Construye simultáneamente el árbol sintáctico, la expresión Lambda nuclear
%% y el almacén de cuantificadores de Cooper.
%% ============================================================================

%! parse_sentence(+Text, -SyntaxTree, -RawLambda, -Readings) is semidet.
parse_sentence(Text, Tree, RawLambda, Readings) :-
    tokenize_es(Text, Tokens),
    phrase(s(Tree, CoreSem, [], Store), Tokens), !,
    beta_normalize(CoreSem, RawLambda),
    all_scope_readings(CoreSem, Store, Readings).

%! parse_question(+Text, -SyntaxTree, -QueryFormula) is semidet.
parse_question(Text, Tree, QueryFormula) :-
    tokenize_es(Text, Tokens),
    phrase(s_interrogative(Tree, query(X, Body), [], Store), Tokens), !,
    findall(query(X, ScopedBody), discharge_store(Body, Store, ScopedBody), RawQueries),
    dedup_alpha(RawQueries, [QueryFormula|_]).

% Oración condicional: "si S1 entonces S2"
s(s_cond(T1, T2), imp(F1, F2), S0, S0) -->
    [si], s_clause(T1, Raw1, [], St1),
    [entonces], s_clause(T2, Raw2, [], St2),
    { all_scope_readings(Raw1, St1, [F1|_]),
      all_scope_readings(Raw2, St2, [F2|_]) }.

% Oración declarativa simple o coordinada ("y", "o")
s(Tree, Sem, S0, S) -->
    s_clause(T1, Sem1, S0, S1),
    s_coord_rest(T1, Sem1, Tree, Sem, S1, S).

s_coord_rest(T1, Sem1, s_conj(T1, y, T2), and(F1, F2), S0, []) -->
    [y], !,
    s_clause(T2, Sem2, [], St2),
    { all_scope_readings(Sem1, S0, [F1|_]),
      all_scope_readings(Sem2, St2, [F2|_]) }.
s_coord_rest(T1, Sem1, s_disj(T1, o, T2), or(F1, F2), S0, []) -->
    [o], !,
    s_clause(T2, Sem2, [], St2),
    { all_scope_readings(Sem1, S0, [F1|_]),
      all_scope_readings(Sem2, St2, [F2|_]) }.
s_coord_rest(T, Sem, T, Sem, S, S) --> [].

% Cláusula nuclear: S -> NP VP
s_clause(s(NPTree, VPTree), Sem, S0, S) -->
    np(NPTree, NPSem, S0, S1),
    vp(VPTree, VPSem, S1, S),
    { Sem = (NPSem @ VPSem) }.

% Oración interrogativa: "¿Quién VP?"
s_interrogative(s_q(pron(W), VPTree), QuerySem, S0, S) -->
    [W], { interrogative_pronoun(W, PronSem) },
    vp(VPTree, VPSem, S0, S),
    { beta_normalize(PronSem @ VPSem, QuerySem) }.

% Sintagma Nominal (NP)
np(np(n_prop(Name)), Sem, S, S) -->
    [Name],
    { proper_noun(Name, Sem) }.

np(np(det(DetWord), NBarTree), PlaceholderSem, S0, S) -->
    [DetWord],
    { determiner(DetWord, quant, DetSem) },
    n_bar(NBarTree, NBarSem, S0, S1),
    { beta_normalize(DetSem @ NBarSem, FullNPSem),
      store_quantifier(FullNPSem, PlaceholderSem, S1, S) }.

% Nivel N' (Sustantivo común con adjetivos o cláusula de relativo "que")
n_bar(Tree, Sem, S0, S) -->
    [NounWord],
    { common_noun(NounWord, NounSem) },
    n_bar_mod(n(NounWord), NounSem, Tree, Sem, S0, S).

n_bar_mod(AccTree, AccSem, FinalTree, FinalSem, S0, S) -->
    [AdjWord],
    { adjective(AdjWord, AdjSem),
      beta_normalize(lam(X, and(AccSem @ X, AdjSem @ X)), CombinedSem) },
    !,
    n_bar_mod(n_adj(AccTree, adj(AdjWord)), CombinedSem, FinalTree, FinalSem, S0, S).

n_bar_mod(AccTree, AccSem, FinalTree, FinalSem, S0, S) -->
    [que],
    vp(VPTree, VPSem, [], RelStore),
    { findall(lam(X, RelBody), discharge_store(VPSem @ X, RelStore, RelBody), RawRels),
      dedup_alpha(RawRels, [RelPred|_]),
      beta_normalize(lam(Z, and(AccSem @ Z, RelPred @ Z)), CombinedSem) },
    !,
    n_bar_mod(n_rel(AccTree, rel(que, VPTree)), CombinedSem, FinalTree, FinalSem, S0, S).

n_bar_mod(Tree, Sem, Tree, Sem, S, S) --> [].

% Sintagma Verbal (VP)
vp(vp_neg(no, VPTree), lam(X, neg(VPSem @ X)), S0, S) -->
    [no], !,
    vp_core(VPTree, VPSem, S0, S).

vp(Tree, Sem, S0, S) -->
    vp_core(Tree, Sem, S0, S).

% Cópula "es un/una N'" (predicación nominal clasificadora)
vp_core(vp_cop(cop(es), det(DetW), NBarTree), NBarSem, S0, S) -->
    [es, DetW],
    { member(DetW, [un, una]) },
    !,
    n_bar(NBarTree, NBarSem, S0, S).

% Cópula "es <Adjetivo>"
vp_core(vp_cop_adj(cop(es), adj(AdjW)), AdjSem, S, S) -->
    [es, AdjW],
    { adjective(AdjW, AdjSem) },
    !.

% Verbo transitivo con "a" personal opcional
vp_core(vp(vt(VerbWord), NPTree), VPSem, S0, S) -->
    [VerbWord],
    { transitive_verb(VerbWord, TVSem) },
    opt_personal_a,
    np(NPTree, ObjNPSem, S0, S),
    { beta_normalize(TVSem @ ObjNPSem, VPSem) }.

% Verbo intransitivo
vp_core(vp(vi(VerbWord)), IVSem, S, S) -->
    [VerbWord],
    { intransitive_verb(VerbWord, IVSem) }.

opt_personal_a --> [a], !.
opt_personal_a --> [].

%% ============================================================================
%% MÓDULO 5: MOTOR DE INFERENCIA Y EVALUADOR DE MODELOS (inference_engine.pl)
%% - Demostrador por Tableaux Semánticos Analíticos (Reglas Alfa, Beta, Delta, Gamma)
%% - Evaluador semántico Tarskiano (sat/2) sobre Modelos de Herbrand
%% - Auditoría de consistencia, Question Answering y pruebas plunit
%% ============================================================================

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

%! run_demo is det.
%  Ejecuta automáticamente el Caso de Uso Demostrativo completo de la sección 5.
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
    format('3. Desambiguación de Alcance (Cooper Storage): "~s"~n', [Amb]),
    parse_sentence(Amb, _, _, AmbReadings),
    forall(nth1(Idx, AmbReadings, R),
           (pretty_fol(R, RStr),
            format('   Lectura ~d: ~s~n              ~q~n', [Idx, RStr, R]))),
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
    ->  format('   - Evaluador sat/2  : VERDADERO en el modelo activo~n', [])
    ;   format('   - Evaluador sat/2  : FALSO~n', [])
    ).

print_report(rejected_contradiction(Tree, ContradictingFOL, RefutationTrace)) :-
    pretty_fol(ContradictingFOL, PrettyStr),
    format('   [RECHAZADA POR CONTRADICCIÓN LÓGICA]~n', []),
    format('   - Árbol Sintáctico : ~q~n', [Tree]),
    format('   - Fórmula en conflicto: ~s (~q)~n', [PrettyStr, ContradictingFOL]),
    format('   - Traza de Refutación Matemática (Tableau Cerrado):~n     ~q~n', [RefutationTrace]).

print_report(parse_error(Text)) :-
    format('   [ERROR SINTÁCTICO] No se pudo analizar: "~s"~n', [Text]).

%! repl_montague is det.
%  Inicia una consola interactiva para ingresar premisas o preguntas en español.
repl_montague :-
    reset_kb,
    writeln('--- Sesión Interactiva Montague (escribe "salir" para terminar) ---'),
    repl_loop.

is_question_input(Line) :-
    (   sub_string(Line, _, _, _, "?")
    ;   tokenize_es(Line, [First|_]),
        interrogative_pronoun(First, _)
    ), !.

repl_loop :-
    write('montague> '), flush_output,
    read_line_to_string(user_input, Line),
    (   Line == "salir" ; Line == end_of_file
    ->  writeln('Sesión finalizada.')
    ;   is_question_input(Line)
    ->  (   ask_question_es(Line, Answers), Answers \= []
        ->  forall(member(E-T, Answers),
                   format('  Respuesta: ~w (Traza: ~q)~n', [E, T]))
        ;   writeln('  No se deduce ninguna entidad con la KB actual.')
        ),
        repl_loop
    ;   assert_sentence_es(Line, Rep),
        print_report(Rep),
        repl_loop
    ).

% --- Pruebas Unitarias con library(plunit) ---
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
