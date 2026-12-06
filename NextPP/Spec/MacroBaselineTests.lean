import NextPP.Preprocessor

def mkPP (kind : TokenType) (spelling : String) : PPToken :=
  { token := { type := kind, text := spelling.toList, offset := 0, fileid := 0 }, hideset := [] }

def ident (s : String) := mkPP .Ident s
def punct (s : String) := mkPP .Punctuator s

def spellings (tokens : List PPToken) : List String :=
  tokens.map fun t => String.ofList t.token.text

#guard spellings (expandTokens 100 [("A", .objectLike [ident "B"]), ("B", .objectLike [ident "x"])] [ident "A"]) == ["x"]
#guard spellings (expandTokens 100 [("ID", .functionLike ["x"] [ident "x"]), ("A", .objectLike [ident "ok"])] [ident "ID", punct "(", ident "A", punct ")"]) == ["ok"]
