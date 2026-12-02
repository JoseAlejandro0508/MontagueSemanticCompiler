:- use_module(library(http/thread_httpd)).
:- use_module(library(http/http_dispatch)).
:- use_module(library(http/http_json)).
:- use_module(library(http/http_parameters)).
:- use_module('Engine/montague_es').
:- use_module('Engine/inference_engine').
:- http_handler(root(api/sendPremise), send_promise, [methods([post])]).
:- http_handler(root(api/reset), reset_api, [methods([post])]).


send_promise(Request):-
    http_read_json_dict(Request, Dict),
    (   get_dict(premise, Dict, Premise)

    ->  consult_text(Premise, Output),
        Result = _{
            ok: true,
            premise: Premise,
            output: Output
        },
        reply_json_dict(Result)
    ;   reply_json_dict(
            _{ok: false, error: "Falta el campo premise"},
            [status(400)]
        )
    ).


reset_api(_Request) :-
    reset_kb,
    reply_json_dict(_{
        ok: true,
        message: "KB reiniciada"
    }).






start_api(Puerto) :-
    http_server(http_dispatch,
                [port(Puerto), workers(10)]),
    format("API disponible en http://localhost:~w~n", [Puerto]).