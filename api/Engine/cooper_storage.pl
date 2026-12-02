
:- module(cooper_storage, [
    store_quantifier/4,
    discharge_store/3,
    all_scope_readings/3,
    dedup_alpha/2
]).

:- use_module(lambda_engine).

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