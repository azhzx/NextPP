# C23 Macro Expansion Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development or superpowers:executing-plans. Steps use checkbox syntax.

**Goal:** Refactor NextPP macro parsing and expansion to implement the confirmed C23 macro features with per-token hidesets, explicit errors, and regression coverage.

**Architecture:** Preserve the existing lexer/tokenizer facade while replacing macro definitions with validated fixed/variadic signatures and splitting parsing, substitution, and rescan into focused modules. Expansion keeps raw and prescanned actuals distinct, applies stringizing/pasting/placemarkers during replacement-list scanning, then rescans the replacement together with the source tail using Prosser hideset semantics.

**Tech Stack:** Lean 4, Lake, existing `NextPP.Lexer`, C23 N3096 semantics; optional GCC/Clang differential checks.

**Spec:** `NextPP/Spec/C23MacroRefactor.design.md`

## Global Constraints

- User scope: C23 macro definitions/expansion; no includes or conditional compilation.
- Support object/function macros, `#`, `##`, C23 anonymous `...` variadics, `__VA_ARGS__`, `__VA_OPT__`; reject GNU named variadic `args...` as unsupported extension.
- Ordinary actuals expand before substitution; #/## operands use raw actuals.
- Function invocation hideset is `(HS(macro-name) ∩ HS(closing-paren)) ∪ {macro}`.
- Exhausting a resource limit returns a typed error, never successful partial output.
- Do not implement GCC comma-swallowing extensions.

## Review Focus

1. Token input is phase-3 preprocessing tokens; comments/line splicing unsupported in current lexer and must be explicit errors/limits.
2. Empty actual vs no actuals, fixed args plus empty variadic, and variadic tail commas; exact arity follows N3096.
3. Mixed raw and expanded occurrences; #/## use raw while ordinary use expands, including f(f(1)).
4. Hideset propagation for macro-name/closing-paren intersection, argument-origin tokens, stringize/paste outputs, placemarkers and cross-boundary calls.
5. ## placement/operands, left-to-right paste, comment-opening spelling and exactly one preprocessing token; classify constraint violation vs implementation rejection of UB.

---

## File map

- Modify `NextPP/Preprocessor.lean`: retain public types/entry points or facade, coordinate module imports and legacy callers.
- Create `NextPP/Preprocessor/MacroTypes.lean`: PPToken metadata, MacroDef signature/variadic model, MacroEnv helpers, error types if appropriate.
- Create `NextPP/Preprocessor/MacroParse.lean`: function parameter definitions, `__VA_OPT__` balanced structure parsing, function-call argument collection.
- Create `NextPP/Preprocessor/MacroSubstitute.lean`: raw/expanded parameter lookup, stringize, paste/relex, placemarker processing, linear replacement-list walk.
- Create `NextPP/Preprocessor/MacroExpand.lean`: object/function invocation detection, hideset merge, cross-boundary rescanning and fuel/error propagation.
- Modify `NextPP/Diagnose.lean`: typed macro errors.
- Create `NextPP/Test/MacroTests.lean` and wire runnable test target in `lakefile.toml` (or Lean `#guard` executable compatible with installed Lean version).
- Leave user-modified `Main.lean`, `Lexer.lean`, toolchain/manifest untouched unless a verified API incompatibility requires a focused adjustment.

## Task 1: Define semantic test harness

**Interfaces:** existing `PreprocessorInput`, `LexerInput`, `lex`, `Token`, `preprocess`; test helpers return token spellings or `Except` error cases.

- [ ] Add `NextPP/Test/MacroTests.lean` with helper lexing source and expanding a supplied macro environment; add baseline cases for object chain, ordinary argument prescan and function macro invocation.
- [ ] Add a Lake test target/command that runs assertions and fails nonzero; run it and confirm the new tests fail only for expected unsupported features while baseline behavior is recorded.
- [ ] Record the existing public API compatibility tests, then use these as gate for subsequent tasks.

## Task 2: Macro signature and errors

**Files:** `MacroTypes.lean`, `MacroParse.lean`, `Diagnose.lean`, `Preprocessor.lean`, tests.
**Produces:** validated `MacroSignature` with fixed names and `VariadicKind` (`none`, anonymous); definition parser returns `Except PreprocessorError MacroDef`.

- [ ] Add failing signature tests for fixed args, empty parameter list, `...`, anonymous `...` syntax and rejection of GNU `args...` extension, duplicate formal, reserved variadic identifiers and malformed separators.
- [ ] Add explicit error constructors for invalid macro definition, malformed parameter list and invalid variadic declaration.
- [ ] Implement definition parsing in a focused module; preserve function-like adjacency requirement for macro name and `(`, while not requiring whitespace absence for call-site invocation.
- [ ] Run signature tests plus `lake build`.

## Task 3: Raw actual collection and variadic binding

**Produces:** argument parser returns raw argument lists and closing token; binder maps fixed and variadic arguments without prescanning.

- [ ] Test N3033 cases: F(...) calls F(), F(a,b), F(EMP); G(X,...) calls G(a), G(a,), G(a,EMP), G(a,b,c); nested parentheses/commas and fixed arity mismatches. Assert absent/empty/expands-empty variadic all trigger __VA_OPT__ omission and tail commas remain in __VA_ARGS__ where applicable.
- [ ] Implement balanced argument collection returning closing PPToken (including hideset) and remainder; distinguish invocation empty actuals by signature arity.
- [ ] Implement C23 anonymous variadic binding and `__VA_ARGS__`; reject GNU named `args...` as unsupported; return arity error rather than declining expansion.
- [ ] Run argument tests and `lake build`.

## Task 4: Token metadata and stringization

**Produces:** PPToken has explicit whitespace-before metadata; `stringize : List PPToken -> Except ... PPToken`.

- [ ] Test empty, leading/trailing/repeated token whitespace, quote/backslash escaping, unchanged token spelling, comments-as-whitespace only if accepted by upstream phase 3, and raw (not expanded) actuals.
- [ ] Add whitespace-before information and initialize it for lexed, expanded, substituted and synthesized tokens; preserve source facade.
- [ ] Implement stringization from raw preprocessing-token spellings, normalization and C literal escapes.
- [ ] Run stringization tests and `lake build`.

## Task 5: Replacement-list substitution, `#`, `##`, placemarkers, `__VA_OPT__`

**Produces:** linear replacement scanner handles parameter mode per occurrence and returns explicit errors.

- [ ] Test ordinary parameter prescan and f(f(1)), adjacent # validation, raw stringization, raw paste, parameter in mixed raw/expanded contexts, placemarkers, ## first/last rejection, chained left-to-right paste, paste-created macro identifier rescan, comment-opening spelling, exact preprocessing-token retokenization and failure.
- [ ] Test `__VA_OPT__` with omitted/explicit empty/nonempty variadics, arguments that expand empty/nonempty, nested parens, comma body, paste adjacency and invalid use in non-variadic definition; include WG14 issue 1064 case as compiler-differential ambiguity test.
- [ ] Implement parameter prescan cache without sharing mutated hidesets across contexts; stringize consumes raw argument; paste operates on raw argument endpoints and retokenizes exact concatenation; remove placemarkers before rescan.
- [ ] Implement C23 `__VA_OPT__` inclusion/removal when variadic actual is absent, empty, or expands empty; preserve placemarker through paste, then remove before rescan. For nonempty expansion, expand contained pp tokens even when VA_OPT is adjacent to ##; document issue 1064 hypothetical-substitution ambiguity policy.
- [ ] Run operator tests and `lake build`.

## Task 6: Prosser hideset rescan and reduced nesting

**Produces:** `expandTokens : Fuel -> MacroEnv -> TokenStream -> Except PreprocessorError TokenStream` with cross-boundary lookahead.

- [ ] Test direct/indirect/self recursion, f(f(1)), macro-name token hideset versus close-paren hideset differing (intersection), later independent macro occurrence, identifier not followed by `(`, function call crossing replacement/source boundary, and neighboring unaffected tokens.
- [ ] Implement hideset set operations and use invocation name/closing paren intersection plus current macro name for function invocation. Object-like behavior uses its corresponding name token set.
- [ ] Rescan replacement tokens concatenated with unconsumed source tail; use small helpers and early error propagation to prevent deeply nested branch logic.
- [ ] Change expansion exhaustion to explicit error; verify no success result exposes partial tokens.
- [ ] Run full macro test suite and `lake build`.

## Task 7: Differential and final validation

- [ ] Run defined cases against fixed Clang/GCC versions and exact `-std=c23` commands; save minimized source snippets and a N3096 clause → design choice → test-ID traceability table; exclude UB cases from equivalence assertions.
- [ ] Run `lake build` and executable test target from a clean build state.
- [ ] Review complete diff for accidentally changed user work, public API breakage, proof/test soundness, unsupported claims, and remaining nested expansion code.
- [ ] Update the design/status documentation with actually implemented support and known limits.

## Self-review notes

- N3096 PDF is not readable by web-fetch; clauses are being triangulated from N3033 WG14 proposal HTML, WG14 issue 1064, and later committee notes. Keep any unresolved wording ambiguity (especially VA_OPT hypothetical expansion side effects) explicit and do not call it fully conforming without further clause verification.
- C23 uses anonymous `...` and `__VA_ARGS__`; reject GNU named `args...` extension rather than inferring support.
- Lexer may not preserve preprocessing whitespace/newlines. PPToken metadata is required; tokenizer injection callers must be migrated or receive a compatibility constructor.
- Public `expandTokens` currently returns a list and uses fuel-truncation; task 6 intentionally changes the internal API to `Except`, while the public `preprocess` facade returns errors.
- There is no separate existing test framework; task 1 pins the minimal runnable test harness before semantics refactor.