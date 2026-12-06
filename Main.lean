import NextPP.Preprocessor

--
def findSourceFile
  : List (String × String) ->
    String ->
    Nat ->
    Option (Nat × String)

  | [], _, _ =>
    none

  | (name, content) :: rest, filename, index =>
    if name == filename then
      some (index, content)
    else
      findSourceFile rest filename (index + 1)

--
def runPP
  (input : PreprocessorInput)
  (filename : String)
  : IO Unit := do

  match findSourceFile input.filemap filename 0 with

  | none =>
    IO.println s!"File not found: {filename}"

  | some (fileid, content) =>
    let source : LexerInput := {
      chars := content.toList
      offset := 0
      fileid := fileid
    }

    match preprocess input source with

    | .error err =>
      IO.println s!"Preprocessor error: {repr err}"

    | .ok tokens =>
      IO.println "Preprocessor output:"

      for ppToken in tokens do
        IO.println s!"Token: {repr ppToken.token}"
        IO.println s!"  hideset: {repr ppToken.hideset}"

--
def main : IO Unit := do

  let input : PreprocessorInput := {
    filemap := [
      ("main.c", "

#define A B
#define B A * A * A
A

    ")]

    tokenizer := lex
  }

  runPP input "main.c"

#eval main
