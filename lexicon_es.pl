%% ============================================================================
%% MÓDULO 4A: lexicon_es.pl
%% Diccionario léxico con asignación de tipos semánticos de Montague:
%% - Nombres propios: tipo <<e,t>,t> (elevación de Montague / type-raising)
%% - Sustantivos comunes y adjetivos: tipo <e,t>
%% - Verbos intransitivos: tipo <e,t>
%% - Verbos transitivos: tipo <<<e,t>,t>, <e,t>>
%% - Determinantes cuantificados: tipo <<e,t>, <<e,t>, t>>
%% ============================================================================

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

% --- Nombres propios: tipo <<e,t>,t> ---
proper_noun(turing,   lam(P, P @ turing)).
proper_noun(godel,    lam(P, P @ godel)).
proper_noun(church,   lam(P, P @ church)).
proper_noun(lovelace, lam(P, P @ lovelace)).
proper_noun(aristoteles, lam(P, P @ aristoteles)).

% --- Sustantivos comunes: tipo <e,t> ---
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

% --- Adjetivos intersectivos: tipo <e,t> ---
adjective(brillante, lam(X, brillante(X))).
adjective(formal,    lam(X, formal(X))).
adjective(complejo,  lam(X, complejo(X))).
adjective(mortal,    lam(X, mortal(X))).

% --- Verbos intransitivos: tipo <e,t> ---
intransitive_verb(programa,  lam(X, programa(X))).
intransitive_verb(razona,    lam(X, razona(X))).
intransitive_verb(investiga, lam(X, investiga(X))).
intransitive_verb(existe,    lam(X, existe(X))).

% --- Verbos transitivos: tipo <<<e,t>,t>, <e,t>> ---
% Reciben un cuantificador generalizado Q (objeto directo) y el sujeto X
transitive_verb(demuestra, lam(Q, lam(X, Q @ lam(Y, demuestra(X, Y))))).
transitive_verb(escribe,   lam(Q, lam(X, Q @ lam(Y, escribe(X, Y))))).
transitive_verb(resuelve,  lam(Q, lam(X, Q @ lam(Y, resuelve(X, Y))))).
transitive_verb(verifica,  lam(Q, lam(X, Q @ lam(Y, verifica(X, Y))))).
transitive_verb(admira,    lam(Q, lam(X, Q @ lam(Y, admira(X, Y))))).

% --- Determinantes cuantificados: tipo <<e,t>, <<e,t>, t>> ---
% Tercer argumento indica si es cuantificador verdadero (quant) para Cooper Storage
determiner(todo,   quant, lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))).
determiner(toda,   quant, lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))).
determiner(cada,   quant, lam(P, lam(Q, forall(X, imp(P @ X, Q @ X))))).
determiner(un,     quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(una,    quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(algun,  quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(alguna, quant, lam(P, lam(Q, exists(X, and(P @ X, Q @ X))))).
determiner(ningun,  quant, lam(P, lam(Q, neg(exists(X, and(P @ X, Q @ X)))))).
determiner(ninguna, quant, lam(P, lam(Q, neg(exists(X, and(P @ X, Q @ X)))))).

% --- Pronombres interrogativos ---
interrogative_pronoun(quien, lam(P, query(X, P @ X))).
interrogative_pronoun(que,   lam(P, query(X, P @ X))).
