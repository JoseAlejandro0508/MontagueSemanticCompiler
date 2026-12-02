:- encoding(utf8).

%% ============================================================================
%% MÓDULO 1: tokenizer.pl
%% Normalización léxica en español mediante library(dcg/basics).
%% Convierte cadenas de texto en listas de átomos en minúscula sin puntuación.
%% ============================================================================

:- module(tokenizer, [tokenize_es/2]).
:- use_module(library(dcg/basics)).

%! tokenize_es(+Input, -Tokens) is det.
%  Acepta un string, átomo o lista de códigos y devuelve la lista de tokens
%  normalizados (minúsculas, vocales con tilde normalizadas y sin signos).
tokenize_es(Input, Tokens) :-
    string_codes(Input, RawCodes),
    maplist(normalize_code, RawCodes, NormCodes),
    phrase(token_list(Tokens), NormCodes), !.

% Normalización de mayúsculas, vocales acentuadas y signos de puntuación
normalize_code(C, Norm) :-
    char_code(Char, C),
    downcase_atom(Char, Lower),
    strip_accent(Lower, CleanChar),
    (   punctuation_char(CleanChar)
    ->  Norm = 32 % Reemplazar puntuación por espacio
    ;   char_code(CleanChar, Norm)
    ).

strip_accent('á', 'a') :- !.
strip_accent('é', 'e') :- !.
strip_accent('í', 'i') :- !.
strip_accent('ó', 'o') :- !.
strip_accent('ú', 'u') :- !.
strip_accent('ü', 'u') :- !.
strip_accent('Á', 'a') :- !.
strip_accent('É', 'e') :- !.
strip_accent('Í', 'i') :- !.
strip_accent('Ó', 'o') :- !.
strip_accent('Ú', 'u') :- !.
strip_accent('Ü', 'u') :- !.
strip_accent(C, C).

punctuation_char('¿').
punctuation_char('?').
punctuation_char('¡').
punctuation_char('!').
punctuation_char('.').
punctuation_char(',').
punctuation_char(';').
punctuation_char(':').
punctuation_char('"').
punctuation_char('\'').
punctuation_char('(').
punctuation_char(')').

% Gramática DCG para extraer palabras separadas por blancos
token_list([Word|Words]) -->
    blanks,
    nonblanks(Codes),
    { Codes \= [], atom_codes(Word, Codes) },
    !,
    token_list(Words).
token_list([]) -->
    blanks.
