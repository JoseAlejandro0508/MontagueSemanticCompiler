%% ============================================================================
%% MÓDULO 2: lambda_engine.pl
%% Motor de Cálculo Lambda de orden superior:
%% - Operador infijo (@) para aplicación funcional asociativa por la izquierda.
%% - Beta-reducción recursiva a forma normal (beta_normalize/2).
%% - Alfa-conversión implícita segura mediante copy_term/2 y unify_with_occurs_check/2.
%% ============================================================================

:- module(lambda_engine, [
    op(100, yfx, @),
    beta_normalize/2,
    alpha_equiv/2,
    pretty_fol/2
]).

:- op(100, yfx, @).

%! beta_normalize(+Expr, -NormalForm) is det.
%  Reduce una expresión del Cálculo Lambda con aplicaciones (@) hasta su
%  forma normal beta, aplicando alfa-conversión vía copy_term/2 para evitar
%  captura de variables libres en cuantificadores o abstracciones anidadas.
beta_normalize(Var, Var) :-
    var(Var), !.

beta_normalize(Fun @ Arg, Result) :-
    !,
    beta_normalize(Fun,NFun),
    beta_normalize(Arg, NArg),
    (   nonvar(NFun), NFun = lam(X, Body)
    ->  % Alfa-conversión segura: copiamos la abstracción antes de unificar
        copy_term(lam(X, Body), lam(XCopy, BodyCopy)),
        unify_with_occurs_check(XCopy, NArg),
        beta_normalize(BodyCopy, Result)
    ;   Result = (NFun @ NArg)
    ).

beta_normalize(Compound, NormalCompound) :-
    compound(Compound),
    !,
    Compound =.. [Functor | Args],
    maplist(beta_normalize, Args, NormalArgs),
    NormalCompound =.. [Functor | NormalArgs].

beta_normalize(Atom, Atom).

%! alpha_equiv(+F1, +F2) is semidet.
%  Verifica si dos fórmulas de Lógica de Primer Orden son alfa-equivalentes.
alpha_equiv(F1, F2) :-
    copy_term(F1, F1Copy),
    copy_term(F2, F2Copy),
    numbervars(F1Copy, 0, N),
    numbervars(F2Copy, 0, N),
    F1Copy == F2Copy.

%! pretty_fol(+Formula, -PrettyString) is det.
%  Convierte una fórmula FOL con variables de Prolog en una representación
%  legible con variables ligadas nombradas (x, y, z, w...).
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
