import NextPP.Lexer

partial def runlexer (input : LexerInput) : IO Unit := do
  match lex input with
  | .error err =>
    IO.println s!"Lexer error: {repr err}"

  | .ok none =>
    IO.println "End of input"

  | .ok (some (token, next)) =>
    IO.println s!"Token: {repr token}"
    runlexer next

def main : IO Unit := do
  let input : LexerInput := {
    chars := "1a/:==<=".toList
    offset := 0
    fileid := 0
  }

  runlexer input

#eval main
