import NextPP.Spec.C23MacroTests

-- An absent right operand contributes a placemarker, not an error.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] (parseMacroSource "a ## __VA_OPT__(b)"))]
    (parseMacroSource "V()")) == some ["a"]

-- Both states must carry the following paste through the VA_OPT operand.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] (parseMacroSource "a ## __VA_OPT__(b) ## c"))]
    (parseMacroSource "V()")) == some ["ac"]
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] (parseMacroSource "a ## __VA_OPT__(b) ## c"))]
    (parseMacroSource "V(y)")) == some ["abc"]

-- Stringizing selects the empty or active VA_OPT sequence before spelling it.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] (parseMacroSource "#__VA_OPT__(x)"))]
    (parseMacroSource "V()")) == some ["\"\""]
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] (parseMacroSource "#__VA_OPT__(x)"))]
    (parseMacroSource "V(y)")) == some ["\"x\""]

-- Active content can become empty after its fixed argument is prescanned.
-- The operand still exists as a placemarker until all pastes are complete.
#guard match substituteChecked 100 ["x", "__VA_ARGS__"]
    [[ident "EMPTY"], [ident "y"]] [[], [ident "y"]]
    (parseMacroSource "__VA_OPT__(x) ## c") with
  | .ok [token] => tokenText token.token == "c" && !token.placemarker
  | _ => false
#guard checkedSpellings (expandTokensChecked 100
    [("EMPTY", .objectLike []),
     ("V", .variadic ["x"] (parseMacroSource "a ## __VA_OPT__(x) ## c"))]
    (parseMacroSource "V(EMPTY,y)")) == some ["ac"]

-- A plain paste chain also consumes each operand exactly once.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .functionLike [] (parseMacroSource "a ## b ## c"))]
    (parseMacroSource "V()")) == some ["abc"]
