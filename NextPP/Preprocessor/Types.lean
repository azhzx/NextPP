import NextPP.Lexer
import NextPP.Diagnose

--
structure PPToken where
  token : Token
  hideset : List String
  leadingSpace : Bool := false
  trailingSpace : Bool := false
  placemarker : Bool := false
  deriving Repr, BEq

--
structure PreprocessorInput where
  filemap : List (String × String)
  tokenizer : LexerInput -> Except PreprocessorError (Option (Token × LexerInput))

--
inductive MacroDef where
  | objectLike (body : List PPToken)
  | functionLike (params : List String) (body : List PPToken)
  | variadic (params : List String) (body : List PPToken)
  deriving Repr, BEq

--
abbrev MacroEnv := List (String × MacroDef)

--
def tokenText (t : Token) : String :=
  String.ofList t.text

--
def tokenName (t : PPToken) : Option String :=
  if t.token.type == .Ident then
    some (tokenText t.token)
  else
    none

--
def isPunct (s : String) (t : PPToken) : Bool :=
  t.token.type == .Punctuator && tokenText t.token == s

--
def lookupMacro (env : MacroEnv) (name : String) : Option MacroDef :=
  match env with
  | [] => none
  | (key, value) :: rest =>
    if key = name then
      some value
    else
      lookupMacro rest name

--
def setMacro
  (env : MacroEnv)
  (name : String)
  (macroDef : MacroDef)
  : MacroEnv :=
  let rest := env.filter (fun entry => decide (entry.1 ≠ name))
  (name, macroDef) :: rest

-- Source locations and hidesets do not participate in macro redefinition compatibility.
def sameReplacement (left right : List PPToken) : Bool :=
  let shape (tokens : List PPToken) := tokens.zipIdx |>.map fun (t, i) =>
    (t.token.type, t.token.text, if i == 0 then false else t.leadingSpace || t.trailingSpace)
  decide (shape left = shape right)

def compatibleMacro (left right : MacroDef) : Bool :=
  match left, right with
  | .objectLike a, .objectLike b => sameReplacement a b
  | .functionLike pa a, .functionLike pb b => pa == pb && sameReplacement a b
  | .variadic pa a, .variadic pb b => pa == pb && sameReplacement a b
  | _, _ => false

--
