import NextPP.Preprocessor

def mkPP (kind : TokenType) (spelling : String) : PPToken :=
  { token := { type := kind, text := spelling.toList, offset := 0, fileid := 0 }, hideset := [] }

def ident (s : String) := mkPP .Ident s
def identSpace (s : String) : PPToken := { (ident s) with leadingSpace := true }
def punct (s : String) := mkPP .Punctuator s

def spellings (tokens : List PPToken) : List String :=
  tokens.map fun t => String.ofList t.token.text

-- Preserve failures instead of silently converting checked errors to empty output.
def checkedSpellings (result : Except PreprocessorError (List PPToken)) : Option (List String) :=
  match result with
  | .ok tokens => some (spellings tokens)
  | .error _ => none

def parseMacroSource (source : String) : List PPToken :=
  let rec loop (fuel : Nat) (input : LexerInput) (out : List PPToken) (space : Bool) : List PPToken :=
    match fuel with
    | 0 => out
    | fuel + 1 =>
      match input.chars with
      | c :: _ =>
        if c.isWhitespace then
          loop fuel { input with chars := input.chars.drop 1, offset := input.offset + 1 } out true
        else
          match lex input with
          | .error _ => out
          | .ok none => out
          | .ok (some (token, next)) =>
            loop fuel next (out ++ [{ token := token, hideset := [], leadingSpace := space }]) false
      | [] => out
  loop (source.length + 1) { chars := source.toList, offset := 0, fileid := 0 } [] false

#guard checkedSpellings (expandTokensChecked 100 [("A", .objectLike [ident "B"]), ("B", .objectLike [ident "x"])] [ident "A"]) == some ["x"]
#guard checkedSpellings (expandTokensChecked 100 [("ID", .functionLike ["x"] [ident "x"]), ("A", .objectLike [ident "ok"])] [ident "ID", punct "(", ident "A", punct ")"]) == some ["ok"]
#guard checkedSpellings (expandTokensChecked 100 [("S", .functionLike ["x"] [punct "#", ident "x"]), ("A", .objectLike [ident "expanded"])] [ident "S", punct "(", ident "A", punct ")"]) == some ["\"A\""]
#guard checkedSpellings (expandTokensChecked 100 [("M", .functionLike ["x"] [punct "#", ident "x", ident "x"]), ("A", .objectLike [ident "expanded"])] [ident "M", punct "(", ident "A", punct ")"]) == some ["\"A\"", "expanded"]
#guard checkedSpellings (expandTokensChecked 100 [("S", .functionLike ["x"] [punct "#", ident "x"])] [ident "S", punct "(", ident "a", identSpace "b", punct ")"]) == some ["\"a b\""]
#guard checkedSpellings (expandTokensChecked 100 [("S", .functionLike ["x"] [punct "#", ident "x"])] [ident "S", punct "(", punct ")"]) == some ["\"\""]
#guard checkedSpellings (expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])] [ident "CAT", punct "(", ident "foo", punct ",", ident "bar", punct ")"]) == some ["foobar"]

#guard checkedSpellings (expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"]), ("PAIR", .objectLike [ident "a", identSpace "b"])] [ident "CAT", punct "(", ident "z", punct ",", ident "PAIR", punct ")"]) == some ["zPAIR"]
-- A parameter used only as an operand of # is not prescanned.
#guard checkedSpellings (expandTokensChecked 100 [("S", .functionLike ["x"] [punct "#", ident "x"]), ("BAD", .functionLike [] [])] [ident "S", punct "(", ident "BAD", punct "(", ident "extra", punct ")", punct ")"]) == some ["\"BAD(extra)\""]

#guard checkedSpellings (expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])] [ident "CAT", punct "(", ident "foo", punct ",", ident "bar", identSpace "tail", punct ")"]) == some ["foobar", "tail"]
#guard checkedSpellings (expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])] [ident "CAT", punct "(", ident "foo", punct ",", punct ")"]) == some ["foo"]

#guard match expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])] [ident "CAT", punct "(", ident "foo", punct ",", ident "bar", ident "tail", punct ")"] with
  | .ok tokens => spellings tokens == ["foobar", "tail"]
  | .error _ => false
#guard checkedSpellings (expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])] [ident "CAT", punct "(", punct ",", ident "bar", punct ")"]) == some ["bar"]
#guard checkedSpellings (expandTokensChecked 100 [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])] [ident "CAT", punct "(", punct ",", punct ")"]) == some []
#guard checkedSpellings (expandTokensChecked 100 [("V", .variadic [] [ident "__VA_ARGS__"])] [ident "V", punct "(", ident "a", punct ",", ident "b", punct ")"]) == some ["a", ",", "b"]
#guard checkedSpellings (expandTokensChecked 100 [("V", .variadic [] [ident "__VA_ARGS__"])] [ident "V", punct "(", punct ")"]) == some []
#guard checkedSpellings (expandTokensChecked 100 [("EMP", .objectLike []), ("V", .variadic ["x"] [ident "x", ident "__VA_OPT__", punct "(", punct ",", ident "__VA_ARGS__", punct ")"]) ] [ident "V", punct "(", ident "a", punct ")"]) == some ["a"]
#guard checkedSpellings (expandTokensChecked 100 [("EMP", .objectLike []), ("V", .variadic [] [ident "__VA_OPT__", punct "(", ident "tag", punct ")", ident "__VA_ARGS__"])] [ident "V", punct "(", ident "EMP", punct ")"]) == some []
#guard checkedSpellings (expandTokensChecked 100 [("V", .variadic [] [ident "__VA_OPT__", punct "(", ident "tag", punct ")", ident "__VA_ARGS__"])] [ident "V", punct "(", ident "a", punct ")"]) == some ["tag", "a"]

#guard checkedSpellings (expandTokensChecked 100 [("V", .variadic [] [ident "__VA_OPT__", punct "(", punct "#", ident "__VA_ARGS__", punct ")"])] [ident "V", punct "(", identSpace "a", identSpace "b", punct ")"]) == some ["\"a b\""]
#guard checkedSpellings (expandTokensChecked 100 [("F", .functionLike ["x"] [ident "x"])] [ident "F", ident "tail"]) == some ["F", "tail"]
-- VA_OPT controls presence; x still denotes the fixed argument p (clang agrees).
#guard checkedSpellings (expandTokensChecked 100 [("M", .variadic ["x"] [ident "__VA_OPT__", punct "(", ident "x", punct "##", ident "x", punct ")"])] [ident "M", punct "(", ident "p", punct ",", ident "a", punct ")"]) == some ["pp"]

#guard checkedSpellings (expandTokensChecked 100 [("M", .variadic ["x"] [ident "__VA_OPT__", punct "(", punct "#", ident "x", punct ")"])] [ident "M", punct "(", identSpace "p", punct ",", ident "a", punct ")"]) == some ["\"p\""]
#guard checkedSpellings (expandTokensChecked 100 [("A", .objectLike [ident "B"]), ("B", .objectLike [ident "A"])] [ident "A"]) == some ["A"]

-- Mixed raw and expanded use of one argument obeys C prescan rules.
#guard checkedSpellings (expandTokensChecked 100 [("BOTH", .functionLike ["x"] [punct "#", ident "x", ident "x"]), ("A", .objectLike [ident "expanded"])] [ident "BOTH", punct "(", ident "A", punct ")"]) == some ["\"A\"", "expanded"]

-- Prescan-only errors are not raised when a parameter is stringized only.
#guard checkedSpellings (expandTokensChecked 100 [("S", .functionLike ["x"] [punct "#", ident "x"]), ("BAD", .functionLike [] [])]
  [ident "S", punct "(", ident "BAD", punct "(", ident "extra", punct ")", punct ")"]) == some ["\"BAD(extra)\""]

-- Duplicate formal parameters are rejected during macro definition parsing.
#guard match parseMacroParams [ident "x", punct ",", ident "x", punct ")"] with
  | .error (.DuplicateMacroParameter "x") => true
  | _ => false

#guard match parseMacroParams [ident "__VA_ARGS__", punct ")"] with
  | .error .InvalidVAArgsUse => true
  | _ => false

#guard match parseMacroParams [ident "x", punct ",", ident "__VA_ARGS__", punct ")"] with
  | .error .InvalidVAArgsUse => true
  | _ => false

def atOffset (token : PPToken) (offset : Nat) : PPToken :=
  { token with token := { token.token with offset := offset } }

#guard match parseDefineLine [punct "#", ident "define", atOffset (ident "F") 0, atOffset (punct "(") 1, ident "x", punct ")", ident "__VA_ARGS__"] with
  | .ok (some (_, .functionLike _ _)) => false
  | .ok (some (_, .objectLike _)) => false
  | .ok (some (_, .variadic _ _)) => false
  | .ok none => false
  | .error .InvalidVAArgsUse => true
  | _ => false

#guard match expandTokensChecked 0 [] [ident "unprocessed"] with
  | .error .MacroExpansionLimitExceeded => true
  | _ => false

#guard match expandTokensChecked 10 [("F", .functionLike ["x"] [ident "x"])] [ident "F", punct "(", ident "a", punct ",", ident "b", punct ")"] with
  | .error (.MacroArgumentCountMismatch "F") => true
  | _ => false

#guard match expandTokensChecked 10 [("S", .functionLike ["x"] [ident "x"])] [ident "S", punct "(", ident "a"] with
  | .error (.UnclosedMacroInvocation "S") => true
  | _ => false

#guard match expandTokensChecked 3 [("F", .functionLike ["x"] [ident "x"]), ("A", .objectLike [ident "F", punct "(", ident "z", punct ")"])] [ident "A"] with
  | .error .MacroExpansionLimitExceeded => true
  | _ => false

#guard match parseMacroParams [ident "x", punct ",", punct "...", ident "oops", punct ")"] with
  | .error .InvalidFunctionLikeMacroParameters => true
  | _ => false

#guard match parseMacroParams [ident "x", punct ",", punct "...", punct ")"] with
  | .ok (["x"], true, []) => true
  | _ => false

#guard match parseMacroParams [punct "...", punct ")"] with
  | .ok ([], true, []) => true
  | _ => false

-- Errors from argument prescan and recursive tails must propagate.
#guard match expandTokensChecked 3 [("ID", .functionLike ["x"] [ident "x"]),
    ("a", .objectLike [ident "b"]), ("b", .objectLike [ident "c"])]
    [ident "ID", punct "(", ident "a", punct ")"] with
  | .error .MacroExpansionLimitExceeded => true
  | _ => false

#guard match expandTokensChecked 10 [("ID", .functionLike ["x"] [ident "x"]),
    ("BAD", .functionLike [] [])]
    [ident "ID", punct "(", ident "BAD", punct "(", ident "extra", punct ")", punct ")"] with
  | .error (.MacroArgumentCountMismatch "BAD") => true
  | _ => false

#guard match expandTokensChecked 2 [] [ident "a", ident "b", ident "c"] with
  | .error .MacroExpansionLimitExceeded => true
  | _ => false

-- Paste operands are raw, even when PAIR would prescan to multiple tokens.
#guard checkedSpellings (expandTokensChecked 100
    [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"]),
     ("PAIR", .objectLike [ident "a", identSpace "b"])]
    [ident "CAT", punct "(", ident "z", punct ",", ident "PAIR", punct ")"]) == some ["zPAIR"]

-- Object-like replacement lists also evaluate ##.
#guard checkedSpellings (expandTokensChecked 100
    [("O", .objectLike [ident "foo", punct "##", ident "bar"])] [ident "O"]) == some ["foobar"]

-- A replacement can form a function invocation with the source tail.
#guard checkedSpellings (expandTokensChecked 100
    [("ALIAS", .objectLike [ident "F"]), ("F", .functionLike ["x"] [ident "x"])]
    [ident "ALIAS", punct "(", ident "ok", punct ")"]) == some ["ok"]

-- An empty invocation supplies the single empty fixed argument of a variadic macro.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic ["x"] [punct "#", ident "x"])]
    [ident "V", punct "(", punct ")"]) == some ["\"\""]

-- Newlines inside a macro argument are whitespace for stringization.
#guard checkedSpellings (preprocess { filemap := [], tokenizer := lex } { chars := "#define S(x) #x\nS(a   b)".toList, offset := 0, fileid := 0 }) == some ["\"a b\""]

-- Only one empty invocation is normalized: F(x) may receive an empty x,
-- while F(x,y) called as F() is an arity error.
#guard match expandTokensChecked 100 [("F", .functionLike ["x", "y"] [ident "x"])] [ident "F", punct "(", punct ")"] with
  | .error (.MacroArgumentCountMismatch "F") => true
  | _ => false

-- A paste which forms multiple tokens is rejected rather than returned unchanged.
#guard match expandTokensChecked 100
    [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])]
    [ident "CAT", punct "(", ident "x", punct ",", punct "+", punct ")"] with
  | .error (.PasteDidNotProduceOneToken "x+") => true
  | _ => false

#guard match expandTokensChecked 100
    [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])]
    [ident "CAT", punct "(", punct "/", punct ",", punct "*", punct ")"] with
  | .error (.PasteDidNotProduceOneToken "/*") => true
  | _ => false

-- Incompatible replacement spellings remain a diagnostic.
#guard match preprocess { filemap := [], tokenizer := lex }
    { chars := "#define A one
#define A two
A".toList, offset := 0, fileid := 0 } with
  | .error (.IncompatibleMacroRedefinition "A") => true
  | _ => false

-- Equivalent definitions at different source offsets are permitted.
#guard checkedSpellings (preprocess { filemap := [], tokenizer := lex }
    { chars := "#define A one
#define A one
A".toList, offset := 0, fileid := 0 }) == some ["one"]

-- Exercise real source whitespace rather than manually tagged tokens.
#guard checkedSpellings (preprocess { filemap := [], tokenizer := lex }
    { chars := "#define S(x) #x\nS(a   b)".toList, offset := 0, fileid := 0 }) == some ["\"a b\""]

#guard match collectLineTokens 100 lex
    { chars := "b".toList, offset := 0, fileid := 0 }
    [{ (ident "a") with trailingSpace := true }] with
  | .ok ([first, second], _, true) =>
      tokenText first.token == "a" && tokenText second.token == "b" && second.leadingSpace
  | _ => false

#guard checkedSpellings (expandTokensChecked 257 [] (List.replicate 256 (ident "plain"))) ==
    some (List.replicate 256 "plain")

#guard match expandTokensChecked 256 [] (List.replicate 256 (ident "plain")) with
  | .error .MacroExpansionLimitExceeded => true
  | _ => false

-- C23 N3033: a variadic macro with one fixed parameter permits V() as empty x and absent variadics.
#guard checkedSpellings (expandTokensChecked 100 [("V", .variadic ["x"] [punct "#", ident "x", ident "__VA_OPT__", punct "(", punct ",", ident "__VA_ARGS__", punct ")"]) ] [ident "V", punct "(", punct ")"]) == some ["\"\""]

