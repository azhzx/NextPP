import NextPP.Preprocessor.Expansion

def validateMacroRedefinition
    (env : MacroEnv)
    (name : String)
    (definition : MacroDef)
    : Except PreprocessorError Unit :=
  match lookupMacro env name with
  | some previous =>
      if compatibleMacro previous definition then
        .ok ()
      else
        .error (.IncompatibleMacroRedefinition name)
  | none =>
      .ok ()

def markLineBoundarySpace
    (pending line : List PPToken)
    : List PPToken :=
  if pending.isEmpty then
    line
  else
    match line with
    | [] =>
        []
    | first :: rest =>
        { first with leadingSpace := true } :: rest

def processLines
    (fuel : Nat)
    (input : PreprocessorInput)
    (source : LexerInput)
    (env : MacroEnv)
    (pending : List PPToken)
    (output : List PPToken)
    : Except PreprocessorError (List PPToken) :=
  match fuel with
  | 0 =>
      .error .PreprocessorFuelExhausted
  | fuel + 1 => do
      let (line, nextSource, eof) ←
        collectLineTokens
          (source.chars.length + 1)
          input.tokenizer
          source
          []

      match parseDefineLine line with
      | .error error =>
          throw error
      | .ok (some (name, definition)) => do
          validateMacroRedefinition env name definition
          let expandedPending ← expandTokensChecked macroExpansionFuel env pending
          let nextOutput := output ++ expandedPending
          let nextEnv := setMacro env name definition
          if eof then
            return nextOutput
          else
            processLines fuel input nextSource nextEnv [] nextOutput
      | .ok none =>
          let line := markLineBoundarySpace pending line
          let nextPending := pending ++ line
          if eof then
            let expandedPending ← expandTokensChecked macroExpansionFuel env nextPending
            return output ++ expandedPending
          else
            processLines fuel input nextSource env nextPending output

def preprocess
    (input : PreprocessorInput)
    (source : LexerInput)
    : Except PreprocessorError (List PPToken) :=
  processLines
    (source.chars.length + 1)
    input
    source
    []
    []
    []
