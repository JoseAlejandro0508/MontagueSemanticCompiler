:- module(lexicon_es, [
    proper_noun/2,
    common_noun/2,
    adjective/2,
    intransitive_verb/2,
    transitive_verb/2,
    determiner/3,
    interrogative_pronoun/2
]).

:- use_module(lambda_engine).
:- use_module(tokenizer).
:- use_module(cooper_storage).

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
common_noun(cientifico,   lam(X, cientifico(X))).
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
