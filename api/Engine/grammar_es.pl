%% ============================================================================
%% MÓDULO 4B: grammar_es.pl
%% Gramática de Cláusulas Definidas (DCG) para el español con:
%% - Construcción simultánea de árbol sintáctico (Tree) y semántica Lambda
%% - Almacén de Cooper (Cooper Store) integrado para desambiguación de alcance
%% - Soporte para oraciones simples, coordinadas ("y", "o", "si... entonces"),
%%   cláusulas de relativo ("que"), cópulas ("es un...", "es <adj>"),
%%   negación ("no") y preguntas interrogativas ("¿Quién...?").
%% ============================================================================

:- module(grammar_es, [
    parse_sentence/4,
    parse_question/3
]).

:- use_module(tokenizer).
:- use_module(lambda_engine).
:- use_module(cooper_storage).
:- use_module(lexicon_es).

%! parse_sentence(+Text, -SyntaxTree, -RawLambda, -Readings) is nondet.
%  Analiza una oración declarativa en español y produce:
%  - SyntaxTree: Árbol de derivación sintáctica
%  - RawLambda: Expresión Lambda composicional antes de descargar Cooper Store
%  - Readings: Lista de fórmulas en Lógica de Primer Orden (lecturas desambiguadas)
parse_sentence(Text, Tree, RawLambda, Readings) :-
    tokenize_es(Text, Tokens),
    phrase(s(Tree, CoreSem, [], Store), Tokens), !,
    beta_normalize(CoreSem, RawLambda),
    all_scope_readings(CoreSem, Store, Readings).

%! parse_question(+Text, -SyntaxTree, -QueryFormula) is nondet.
%  Analiza una oración interrogativa (ej. "¿Quién demuestra un teorema?")
%  y devuelve la consulta formal query(X, Condición(X)).
parse_question(Text, Tree, QueryFormula) :-
    tokenize_es(Text, Tokens),
    phrase(s_interrogative(Tree, query(X, Body), [], Store), Tokens), !,
    findall(query(X, ScopedBody), discharge_store(Body, Store, ScopedBody), RawQueries),
    dedup_alpha(RawQueries, [QueryFormula|_]).

% --- Nivel Oracional (S) ---
% Condicional: "si S1 entonces S2"
s(s_cond(T1, T2), imp(F1, F2), S0, S0) -->
    [si], s_clause(T1, Raw1, [], St1),
    [entonces], s_clause(T2, Raw2, [], St2),
    { all_scope_readings(Raw1, St1, [F1|_]),
      all_scope_readings(Raw2, St2, [F2|_]) }.

% Oración simple o coordinada con "y" / "o"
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

% Cláusula declarativa básica: S -> NP VP
s_clause(s(NPTree, VPTree), Sem, S0, S) -->
    np(NPTree, NPSem, S0, S1),
    vp(VPTree, VPSem, S1, S),
    { Sem = (NPSem @ VPSem) }.

% --- Oración Interrogativa ---
% "¿Quién VP?"
s_interrogative(s_q(pron(W), VPTree), QuerySem, S0, S) -->
    [W], { interrogative_pronoun(W, PronSem) },
    vp(VPTree, VPSem, S0, S),
    { beta_normalize(PronSem @ VPSem, QuerySem) }.

% --- Sintagma Nominal (NP) ---
% Caso 1: Nombre propio (se evalúa in-situ sin necesidad de Cooper Store)
np(np(n_prop(Name)), Sem, S, S) -->
    [Name],
    { proper_noun(Name, Sem) }.

% Caso 2: Determinante cuantificado + N' (se almacena en Cooper Store)
np(np(det(DetWord), NBarTree), PlaceholderSem, S0, S) -->
    [DetWord],
    { determiner(DetWord, quant, DetSem) },
    n_bar(NBarTree, NBarSem, S0, S1),
    { beta_normalize(DetSem @ NBarSem, FullNPSem),
      store_quantifier(FullNPSem, PlaceholderSem, S1, S) }.

% --- Nivel N' (Sustantivo común + modificadores adjetivales o cláusula relativa) ---
n_bar(Tree, Sem, S0, S) -->
    [NounWord],
    { common_noun(NounWord, NounSem) },
    n_bar_mod(n(NounWord), NounSem, Tree, Sem, S0, S).

% Modificador por adjetivo intersectivo: "investigador brillante"
n_bar_mod(AccTree, AccSem, FinalTree, FinalSem, S0, S) -->
    [AdjWord],
    { adjective(AdjWord, AdjSem),
      beta_normalize(lam(X, and(AccSem @ X, AdjSem @ X)), CombinedSem) },
    !,
    n_bar_mod(n_adj(AccTree, adj(AdjWord)), CombinedSem, FinalTree, FinalSem, S0, S).

% Modificador por cláusula de relativo: "investigador que VP"
% Nota: El alcance de cuantificadores dentro de una cláusula relativa es local (isla)
n_bar_mod(AccTree, AccSem, FinalTree, FinalSem, S0, S) -->
    [que],
    vp(VPTree, VPSem, [], RelStore),
    { findall(lam(X, RelBody), discharge_store(VPSem @ X, RelStore, RelBody), RawRels),
      dedup_alpha(RawRels, [RelPred|_]),
      beta_normalize(lam(Z, and(AccSem @ Z, RelPred @ Z)), CombinedSem) },
    !,
    n_bar_mod(n_rel(AccTree, rel(que, VPTree)), CombinedSem, FinalTree, FinalSem, S0, S).

% Sin más modificadores
n_bar_mod(Tree, Sem, Tree, Sem, S, S) --> [].

% --- Sintagma Verbal (VP) ---
% Negación verbal: "no VP"
vp(vp_neg(no, VPTree), lam(X, neg(VPSem @ X)), S0, S) -->
    [no], !,
    vp_core(VPTree, VPSem, S0, S).

vp(Tree, Sem, S0, S) -->
    vp_core(Tree, Sem, S0, S).

% Verbo copulativo con predicado nominal clasificador: "es un investigador que programa"
vp_core(vp_cop(cop(es), det(DetW), NBarTree), NBarSem, S0, S) -->
    [es, DetW],
    { member(DetW, [un, una]) },
    !,
    n_bar(NBarTree, NBarSem, S0, S).

% Verbo copulativo con adjetivo predicativo: "es brillante" / "es mortal"
vp_core(vp_cop_adj(cop(es), adj(AdjW)), AdjSem, S, S) -->
    [es, AdjW],
    { adjective(AdjW, AdjSem) },
    !.

% Verbo transitivo con preposición "a" personal opcional: "admira a Turing" / "demuestra un teorema"
vp_core(vp(vt(VerbWord), NPTree), VPSem, S0, S) -->
    [VerbWord],
    { transitive_verb(VerbWord, TVSem) },
    opt_personal_a,
    np(NPTree, ObjNPSem, S0, S),
    { beta_normalize(TVSem @ ObjNPSem, VPSem) }.

% Verbo intransitivo: "programa" / "razona"
vp_core(vp(vi(VerbWord)), IVSem, S, S) -->
    [VerbWord],
    { intransitive_verb(VerbWord, IVSem) }.

opt_personal_a --> [a], !.
opt_personal_a --> [].
