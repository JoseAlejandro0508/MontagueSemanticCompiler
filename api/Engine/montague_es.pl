:- encoding(utf8).

%% ==========================================================================
%% Librería pública del compilador Montague para español.
%% ==========================================================================


:- module(montague_es, [consult_text/2]).

:-use_module(inference_engine).
:-use_module(lambda_engine).
:-use_module(tokenizer).
:-use_module(grammar_es).
:-use_module(lexicon_es).

is_question_input(Line) :-
    (   sub_string(Line, _, _, _, "?")
    ;   tokenize_es(Line, [First|_]),
        interrogative_pronoun(First, _)
    ), !.
print_report(accepted(Tree, _RawLambda, _Readings, ChosenFOL, Model), Text) :-
    pretty_fol(ChosenFOL, PrettyStr),
    with_output_to(string(Text),
        (   format('   [ACEPTADA EN KB]~n', []),
            format('   - Árbol Sintáctico : ~q~n', [Tree]),
            format('   - Fórmula FOL      : ~s~n', [PrettyStr]),
            format('   - Término Prolog   : ~q~n', [ChosenFOL]),
            format('   - Modelo Tarskiano : ~q~n', [Model]),
            (   sat(Model, ChosenFOL)
            ->  format('   - Evaluador sat/2  : VERDADERO en el modelo activo~n', [])
            ;   format('   - Evaluador sat/2  : FALSO~n', [])
            )
        )).

print_report(rejected_contradiction(Tree, ContradictingFOL, RefutationTrace), Text) :-
    pretty_fol(ContradictingFOL, PrettyStr),
    with_output_to(string(Text),
        (   format('   [RECHAZADA POR CONTRADICCIÓN LÓGICA]~n', []),
            format('   - Árbol Sintáctico : ~q~n', [Tree]),
            format('   - Fórmula en conflicto: ~s (~q)~n', [PrettyStr, ContradictingFOL]),
            format('   - Traza de Refutación Matemática (Tableau Cerrado):~n     ~q~n', [RefutationTrace])
        )).

print_report(parse_error(TextValue), Text) :-
    with_output_to(string(Text),
        format('   [ERROR SINTÁCTICO] No se pudo analizar: "~s"~n', [TextValue])).

print_report(Rep) :-
    print_report(Rep, Text),
    format('~s', [Text]).

consult(Input, Output) :-
    is_question_input(Input)
    ->  (   ask_question_es(Input, Answers), Answers \= []
        ->  with_output_to(string(Output),
                forall(member(E-T, Answers),
                       format('  Respuesta: ~w (Traza: ~q)~n', [E, T])))
        ;   Output = "No se deduce ninguna entidad con la KB actual."
        )
    ;   assert_sentence_es(Input, Rep),
        print_report(Rep, Output).

consult_text(Input, Output) :-
    consult(Input, Output).

