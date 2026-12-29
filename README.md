# NextPP

NextPP is a Lean 4 project for a machine-checked formalization of C23 macro
definition and expansion semantics.

## Current scope

The implementation accepts a preprocessing-token stream and covers object-like
and function-like macros, stringizing (`#`), token pasting (`##`), C23 anonymous
variadic macros, `__VA_ARGS__`, `__VA_OPT__`, and per-token macro hidesets.
Malformed definitions and resource exhaustion are reported as explicit errors.

This is not yet a complete C23 preprocessor. Include and conditional directives,
translation-phase line splicing, comment-to-whitespace conversion, full
preprocessing-token classification, expansion provenance, and an end-to-end
correctness theorem are not implemented. See
[`NextPP/Spec/C23MacroRefactor.design.md`](NextPP/Spec/C23MacroRefactor.design.md)
for the detailed boundary and remaining work.

## Build and tests

```sh
lake build
lake exe c23MacroTests
```

The regression executable compiles the `#guard` suites under `NextPP/Spec`.
The Lean theorem modules are also imported by the `NextPP` library.

## Module layout

- `NextPP/Preprocessor/Types.lean`: tokens, macro definitions, and environments.
- `NextPP/Preprocessor/TokenOps.lean` and `MacroArguments.lean`: hidesets,
  token helpers, and invocation argument collection.
- `NextPP/Preprocessor/Replacement.lean` and `Definition.lean`: replacement
  operators and macro definition validation.
- `NextPP/Preprocessor/LineTokens.lean`, `Expansion.lean`, and `Source.lean`:
  source token collection, macro rescan, and the source-processing facade.
- `NextPP/Preprocessor/EnvironmentSemantics.lean` and `ExpansionSemantics.lean`:
  declarative lookup semantics and proved expansion invariants.
- `NextPP/Preprocessor/Properties.lean`: proved invariants for environment
  updates, hideset intersection, and replacement compatibility.

The current proofs establish environment lookup determinism and implementation
agreement, hideset suppression, the requirement that function-like macros be
followed by `(`, identity expansion for inert streams, and supporting data
invariants. They do not establish that macro substitution and rescan conform
to the full C23 standard.
