:- use_module(tokenizer).
:- use_module(lambda_engine).
:- use_module(cooper_storage).
:- use_module(lexicon_es).
:- use_module(grammar_es).
:- use_module(inference_engine).
%! repl_montague is det.
%  Inicia una consola interactiva para ingresar premisas o preguntas en español.
repl_montague :-
    reset_kb,
    writeln('--- Sesión Interactiva Montague (escribe "salir" para terminar) ---'),
    repl_loop.

repl_loop :-
    write('montague> '), flush_output,
    read_line_to_string(user_input, Line),
    (   Line == "salir" ; Line == end_of_file
    ->  writeln('Sesión finalizada.')
    ;   sub_string(Line, _, _, _, "?")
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
