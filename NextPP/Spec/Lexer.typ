= Lexer scanner specification

This document states functional properties of the scanner helpers in
NextPP/Lexer.lean. Lists are sequences of characters. In the formulas,
++ denotes list concatenation; single-letter symbols stand for lists or
characters as indicated in the surrounding text.

== Shared scan contract

For a scan returning a pair (matched, remaining), the consumed and
unconsumed pieces reconstruct the input (including any prefix supplied as
an accumulator):

$ m ++ r = p ++ x $

== Whitespace scanner

For takeWhileChars(input, predicate) = (matched, remaining):

$ m ++ r = x $

Every character in matched satisfies the predicate, and either
remaining is empty or its first character does not satisfy the
predicate. (The current Lean proof establishes reconstruction; the maximality
property is stated as a specification target.)

== Preprocessing-number scanner

For scanPPNumber(prefix, input, previous) returning
(matched, remaining):

$ m ++ r = p ++ x $

A character is consumed if it is alphanumeric, underscore, or dot; plus/minus
is additionally consumed only when the previous character is one of
e, E, p, P. This is the implementation's simplified preprocessing-number
rule; it is not a claim of full C standard conformance.

== Quoted scanner

For scanAfterQuoted(quote, prefix, input) = some(matched, remaining):

$ m ++ r = p ++ x $

A successful result ends at the first unescaped occurrence of quote.
Backslash consumes itself and the following character as a pair. A newline
before the closing quote, or a trailing unmatched backslash, returns failure.
Successful-result reconstruction is a specification target; it is not yet
proved as a Lean theorem.

== Prefix matching and punctuators

$ f(x, x) = #true $

$ f(x, x ++ y) = #true $

The punctuator search returns the first candidate in punctuators whose
character sequence is a prefix of the input, paired with the input after that
prefix. This is candidate-list order; longest-match behavior depends on the
ordering of punctuators.

== Token and input state

For makeToken(type, text, input), fields are preserved exactly:

$ (k, s, o, f) = (k, s, o, f) $

For nextInput(remaining, matched, input):

$ (r, o + |m|, f) $

== Lexer result

For a successful lex(input) result containing (token, next),
the token's text is the consumed prefix, its location is inherited from the
input, and the next input starts at the first unconsumed character with the
offset advanced by the token text length. Empty input returns no token;
unrecognized input and malformed quoted literals return
ExpectedToken.

The proved Lean helper lemmas in NextPP/Spec/LexerSpec.lean cover scan
reconstruction, prefix-match identities, constant predicates, malformed quote
inputs, and token/input state fields.

Maximality of takeWhileChars, punctuator search selection, and end-to-end
lex branch guarantees remain specification targets; they are not yet proved
as Lean theorems.
