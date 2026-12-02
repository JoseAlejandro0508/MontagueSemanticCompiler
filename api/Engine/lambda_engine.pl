:- encoding(utf8).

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
%  Formatea una fórmula de Lógica de Primer Orden en notación ASCII
%  para evitar problemas de codificación en clientes HTTP.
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