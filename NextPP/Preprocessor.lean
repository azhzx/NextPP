import NextPP.Lexer
import NextPP.Diagnose

--
structure PPToken where
  token : Token
  hideset : List String
  deriving Repr, BEq

--
structure PreprocessorInput where
  filemap : List (String × String)
  tokenizer : LexerInput -> Except PreprocessorError (Option (Token × LexerInput))

--
inductive MacroDef where
  | objectLike (body : List PPToken)
  | functionLike (params : List String) (body : List PPToken)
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
def lookupMacro : MacroEnv -> String -> Option MacroDef
  | [], _ => none
  | (key, value) :: rest, name =>
    if key == name then
      some value
    else
      lookupMacro rest name

--
def setMacro
  (env : MacroEnv)
  (name : String)
  (macroDef : MacroDef)
  : MacroEnv :=
  let rest := env.filter (fun entry => entry.1 != name)
  (name, macroDef) :: rest

--
def addNames (base : List String) : List String -> List String
  | [] => base
  | name :: rest =>
    let next :=
      if base.contains name then
        base
      else
        base ++ [name]
    addNames next rest

--
def markToken (names : List String) (t : PPToken) : PPToken :=
  { t with hideset := addNames t.hideset names }

--
def markTokens (names : List String) (tokens : List PPToken) : List PPToken :=
  tokens.map (markToken names)

--
def lookupParam
  (params : List String)
  (args : List (List PPToken))
  (name : String)
  : Option (List PPToken) :=
  match params, args with
  | p :: ps, a :: arest =>
    if p == name then
      some a
    else
      lookupParam ps arest name
  | _, _ => none

--
def substitute
  (params : List String)
  (args : List (List PPToken))
  (body : List PPToken)
  : List PPToken :=
  match body with
  | [] => []
  | t :: rest =>
    match tokenName t with
    | none =>
      t :: substitute params args rest
    | some name =>
      match lookupParam params args name with
      | some arg =>
        arg ++ substitute params args rest
      | none =>
        t :: substitute params args rest

--
def parseMacroArgs :
  Nat ->
  Nat ->
  List PPToken ->
  List (List PPToken) ->
  List PPToken ->
  Option (List (List PPToken) × List PPToken)

  | 0, _, _, _, _ => none

  | fuel + 1, depth, current, args, tokens =>
    match tokens with
    | [] => none
    | t :: rest =>
      if isPunct "(" t then
        parseMacroArgs fuel (depth + 1)
          (current ++ [t]) args rest
      else if isPunct ")" t then
        if depth == 0 then
          let finalArgs :=
            if current.isEmpty && args.isEmpty then
              []
            else
              args ++ [current]
          some (finalArgs, rest)
        else
          parseMacroArgs fuel (depth - 1)
            (current ++ [t]) args rest
      else if isPunct "," t && depth == 0 then
        parseMacroArgs fuel depth [] (args ++ [current]) rest
      else
        parseMacroArgs fuel depth
          (current ++ [t]) args rest

--
def parseMacroParamsTail
  (params : List String)
  (tokens : List PPToken)
  : Option (List String × List PPToken) :=
  match tokens with
  | [] => none
  | t :: rest =>
    if isPunct ")" t then
      some (params, rest)
    else if isPunct "," t then
      match rest with
      | next :: tail =>
        match tokenName next with
        | some name =>
          if params.contains name then
            none
          else
            parseMacroParamsTail (params ++ [name]) tail
        | none => none
      | [] => none
    else
      none

--
def parseMacroParams
  (tokens : List PPToken)
  : Option (List String × List PPToken) :=
  match tokens with
  | [] => none
  | t :: rest =>
    if isPunct ")" t then
      some ([], rest)
    else
      match tokenName t with
      | some name =>
        parseMacroParamsTail [name] rest
      | none => none

--
def parseDefineLine
  (line : List PPToken)
  : Except PreprocessorError (Option (String × MacroDef)) :=
  match line with
  | [] => .ok none
  | hash :: rest =>
    if !isPunct "#" hash then
      .ok none
    else
      match rest with
      | [] =>
        .error .IncompletePreprocessingDirective
      | directive :: rest =>
        if tokenName directive != some "define" then
          .error .UnsupportedDirectives
        else
          match rest with
          | [] =>
            .error .DefineRequiresAMacroName
          | nameToken :: afterName =>
            match tokenName nameToken with
            | none =>
              .error .MacroNameMustBeAnIdentifier
            | some name =>
              match afterName with
              | lparen :: bodyStart =>
                let adjacent :=
                  nameToken.token.offset +
                    nameToken.token.text.length ==
                      lparen.token.offset

                if isPunct "(" lparen && adjacent then
                  match parseMacroParams bodyStart with
                  | none =>
                    .error .InvalidFunctionLikeMacroParameters
                  | some (params, body) =>
                    .ok (some (
                      name,
                      .functionLike params body
                    ))
                else
                  .ok (some (
                    name,
                    .objectLike afterName
                  ))
              | [] =>
                .ok (some (
                  name,
                  .objectLike []
                ))

--
def skipHorizontalWhitespace
  : List Char -> Nat × List Char
  | [] => (0, [])
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\r' then
      let (count, remaining) := skipHorizontalWhitespace rest
      (count + 1, remaining)
    else
      (0, c :: rest)

--
def skipWhitespaceInput (input : LexerInput) : LexerInput :=
  let (count, remaining) := skipHorizontalWhitespace input.chars
  {
    input with
    chars := remaining
    offset := input.offset + count
  }

--
def collectLineTokens
  (fuel : Nat)
  (tokenizer : LexerInput -> Except PreprocessorError (Option (Token × LexerInput)))
  (input : LexerInput)
  (tokens : List PPToken)
  : Except PreprocessorError (List PPToken × LexerInput × Bool) :=

  match fuel with
  | 0 =>
    .error .TokenizationFuelExhausted
  | fuel + 1 =>
    let input := skipWhitespaceInput input

    match input.chars with
    | [] =>
      .ok (tokens, input, true)
    | '\n' :: rest =>
      .ok (
        tokens,
        {
          input with
          chars := rest
          offset := input.offset + 1
        },
        false
      )
    | _ =>
      match tokenizer input with
      | .error err =>
        .error err
      | .ok none =>
        .ok (tokens, input, true)
      | .ok (some (token, next)) =>
        let ppToken : PPToken := {
          token := token
          hideset := []
        }
        collectLineTokens fuel tokenizer next
          (tokens ++ [ppToken])

--
def macroExpansionFuel : Nat := 100000

--
def expandTokens :
  Nat -> MacroEnv -> List PPToken -> List PPToken

  | 0, _, tokens => tokens

  | fuel + 1, _, [] => []

  | fuel + 1, env, t :: rest =>
    match tokenName t with
    | none =>
      t :: expandTokens fuel env rest
    | some name =>
      if t.hideset.contains name then
        t :: expandTokens fuel env rest
      else
        match lookupMacro env name with
        | none =>
          t :: expandTokens fuel env rest

        | some (.objectLike body) =>
          let hide := addNames t.hideset [name]
          let replacement := markTokens hide body
          expandTokens fuel env (replacement ++ rest)

        | some (.functionLike params body) =>
          match rest with
          | lparen :: afterRest =>
            if isPunct "(" lparen then
              match parseMacroArgs fuel 0 [] [] afterRest with
              | none =>
                t :: expandTokens fuel env rest
              | some (args, remaining) =>
                if args.length != params.length then
                  t :: expandTokens fuel env rest
                else
                  let expandedArgs :=
                    args.map (fun arg =>
                      expandTokens fuel env arg
                    )

                  let substituted :=
                    substitute params expandedArgs body

                  let hide :=
                    addNames t.hideset [name]

                  let replacement :=
                    markTokens hide substituted

                  expandTokens fuel env
                    (replacement ++ remaining)
            else
              t :: expandTokens fuel env rest
          | [] =>
            t :: expandTokens fuel env rest

--
def tokensToPP (tokens : List Token) : List PPToken :=
  tokens.map fun t =>
    { token := t, hideset := [] }

--
def expand
  (fuel : Nat)
  (env : MacroEnv)
  (tokens : List Token)
  : List Token :=
  (expandTokens fuel env (tokensToPP tokens)).map
    fun t => t.token

--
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
  | fuel + 1 =>
    match collectLineTokens
      (source.chars.length + 1)
      input.tokenizer
      source
      [] with

    | .error err =>
      .error err

    | .ok (line, next, eof) =>
      match parseDefineLine line with
      | .error err =>
        .error err

      | .ok (some (name, macroDef)) =>
        let expanded :=
          expandTokens macroExpansionFuel env pending

        let nextOutput := output ++ expanded
        let nextEnv := setMacro env name macroDef

        if eof then
          .ok nextOutput
        else
          processLines fuel input next nextEnv [] nextOutput

      | .ok none =>
        let nextPending := pending ++ line

        if eof then
          .ok (
            output ++
            expandTokens macroExpansionFuel env nextPending
          )
        else
          processLines fuel input next env nextPending output

--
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
