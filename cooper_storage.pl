%% ============================================================================
%% MÓDULO 3: cooper_storage.pl
%% Algoritmo de Cooper Storage para resolución de ambigüedades de alcance
%% cuantificacional (lectura superficial ∀∃ vs. lectura inversa ∃∀).
%% ============================================================================

:- module(cooper_storage, [
    store_quantifier/4,
    discharge_store/3,
    all_scope_readings/3
]).

:- use_module(lambda_engine).

%! store_quantifier(+NP_Sem, -PlaceholderSem, +InStore, -OutStore) is multi.
%  Dado el significado de un Sintagma Nominal cuantificado (tipo <<e,t>,t>),
%  permite dos caminos mediante backtracking:
%  1. Almacenar el cuantificador q(Var, NP_Sem) en el Cooper Store y dejar un
%     ascensor de tipo lam(P, P @ Var) en su posición sintáctica.
%  2. Opcionalmente mantenerlo in-situ (útil cuando es un nombre propio).
store_quantifier(NP_Sem, lam(P, P @ X), Store, [q(X, NP_Sem) | Store]).

%! discharge_store(+CoreFormula, +Store, -ScopedFOL) is nondet.
%  Descarga no determinísticamente los cuantificadores almacenados en Store
%  usando select/3 (generando todas las permutaciones de alcance) y aplica
%  beta-normalización para obtener la fórmula final en Lógica de Primer Orden.
discharge_store(CoreFormula, [], NormalFOL) :-
    beta_normalize(CoreFormula, NormalFOL).

discharge_store(CoreFormula, Store, ScopedFOL) :-
    Store \= [],
    select(q(X, QuantifierSem), Store, RemainingStore),
    discharge_store(CoreFormula, RemainingStore, InnerFOL),
    beta_normalize(QuantifierSem @ lam(X, InnerFOL), ScopedFOL).

%! all_scope_readings(+CoreFormula, +Store, -UniqueReadings) is det.
%  Genera todas las lecturas de alcance cuantificacional posibles eliminando
%  fórmulas alfa-equivalentes duplicadas (por ejemplo, cuando intervienen
%  nombres propios cuyo orden de descarga es conmutativo).
all_scope_readings(CoreFormula, Store, UniqueReadings) :-
    findall(FOL, discharge_store(CoreFormula, Store, FOL), RawReadings),
    dedup_alpha(RawReadings, UniqueReadings).

dedup_alpha([], []).
dedup_alpha([F|Fs], [F|RestUnique]) :-
    exclude(alpha_equiv(F), Fs, Filtered),
    dedup_alpha(Filtered, RestUnique).
