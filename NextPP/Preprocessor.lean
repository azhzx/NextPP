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

-- Source locations and hidesets do not participate in macro redefinition compatibility.
def sameReplacement (left right : List PPToken) : Bool :=
  let shape (tokens : List PPToken) := tokens.zipIdx |>.map fun (t, i) =>
    (t.token.type, t.token.text, if i == 0 then false else t.leadingSpace || t.trailingSpace)
  shape left == shape right

def compatibleMacro (left right : MacroDef) : Bool :=
  match left, right with
  | .objectLike a, .objectLike b => sameReplacement a b
  | .functionLike pa a, .functionLike pb b => pa == pb && sameReplacement a b
  | .variadic pa a, .variadic pb b => pa == pb && sameReplacement a b
  | _, _ => false

--
def addNames (base : List String) (names : List String) : List String :=
  match names with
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

def hideIntersect (left right : List String) : List String := left.filter right.contains

def joinArguments (args : List (List PPToken)) : List PPToken :=
  match args with
  | [] => []
  | first :: rest => rest.foldl (fun acc arg => acc ++ [{ token := ⟨.Punctuator, [','], 0, 0⟩, hideset := [] }] ++ arg) first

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
def parseMacroArgs
  (fuel : Nat)
  (depth : Nat)
  (current : List PPToken)
  (args : List (List PPToken))
  (tokens : List PPToken)
  : Option (List (List PPToken) × PPToken × List PPToken) :=

  match fuel with
  | 0 => none
  | fuel + 1 =>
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
          some (finalArgs, t, rest)
        else
          parseMacroArgs fuel (depth - 1)
            (current ++ [t]) args rest
      else if isPunct "," t && depth == 0 then
        parseMacroArgs fuel depth [] (args ++ [current]) rest
      else
        parseMacroArgs fuel depth
          (current ++ [t]) args rest

-- Stringizing uses raw spelling; ordinary occurrences use prescanned arguments.
def stringizeArgument (arg : List PPToken) : PPToken :=
  let spelling := (arg.foldl (fun (acc : String × Bool) t =>
    let text := acc.1 ++ (if !acc.1.isEmpty && (t.leadingSpace || acc.2) then " " else "") ++ tokenText t.token
    (text, t.trailingSpace)) ("", false)).1
  let escaped := String.ofList (spelling.toList.flatMap fun c =>
    if c == '\\' || c == '"' then ['\\', c] else [c])
  { token := ⟨.StringLiteral, ("\"" ++ escaped ++ "\"").toList, 0, 0⟩, hideset := [] }

def pasteTokens (left right : PPToken) : Except PreprocessorError PPToken := do
  if left.placemarker then return right
  if right.placemarker then return left
  let spelling := tokenText left.token ++ tokenText right.token
  match lex { chars := spelling.toList, offset := 0, fileid := left.token.fileid } with
  | .ok (some (token, remaining)) =>
    if remaining.chars.isEmpty then
      return { left with token := token, hideset := hideIntersect left.hideset right.hideset }
    else throw (.PasteDidNotProduceOneToken spelling)
  | _ => throw (.PasteDidNotProduceOneToken spelling)

def substituteChecked (fuel : Nat) (params : List String)
    (raw expanded : List (List PPToken)) (body : List PPToken)
    (pasteNext : Bool := false) : Except PreprocessorError (List PPToken) := do
  match fuel with
  | 0 => throw .MacroReplacementLimitExceeded
  | fuel + 1 =>
    match body with
    | [] => return if pasteNext then [{ token := ⟨.Punctuator, [], 0, 0⟩, hideset := [], placemarker := true }] else []
    | t :: rest =>
      -- Every operand, including a VA_OPT placemarker, consumes the next paste.
      -- pasteNext only selects raw parameter spelling for a right operand.
      let finish := fun (chunk remaining : List PPToken) => do
        if remaining.head?.any (isPunct "##") then
          let rhs ← substituteChecked fuel params raw expanded (remaining.drop 1) true
          match chunk.reverse, rhs with
          | left :: preceding, right :: following =>
            let pasted ← pasteTokens left right
            return preceding.reverse ++ [pasted] ++ following
          | _, _ => throw .InvalidPasteOperand
        else
          return chunk ++ (← substituteChecked fuel params raw expanded remaining)
      if t.placemarker then
        finish [t] rest
      else if isPunct "#" t then
        match rest with
        | operand :: tail =>
          if tokenName operand == some "__VA_OPT__" then
            match tail with
            | opener :: afterOpen =>
              if !isPunct "(" opener then throw .InvalidVAOpt
              match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
              | some (pieces, _, remaining) =>
                let content := joinArguments pieces
                let active := !((lookupParam params expanded "__VA_ARGS__").getD []).isEmpty
                let substituted ← substituteChecked fuel params raw expanded (if active then content else [])
                let sequence := substituted.filter (fun token => !token.placemarker)
                finish [stringizeArgument sequence] remaining
              | none => throw .InvalidVAOpt
            | [] => throw .InvalidVAOpt
          else
            match tokenName operand >>= lookupParam params raw with
            | none => throw .InvalidStringizeOperand
            | some arg => finish [stringizeArgument arg] tail
        | [] => throw .InvalidStringizeOperand
      else if tokenName t == some "__VA_OPT__" then
        match rest with
        | opener :: afterOpen =>
          if !isPunct "(" opener then throw .InvalidVAOpt
          match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
          | none => throw .InvalidVAOpt
          | some (pieces, _, remaining) =>
            let content := joinArguments pieces
            let active := !((lookupParam params expanded "__VA_ARGS__").getD []).isEmpty
            let resolved ← substituteChecked fuel params raw expanded (if active then content else [])
            let adjacent := pasteNext || remaining.head?.any (isPunct "##")
            let chunk := match resolved with
              | first :: tail => { first with leadingSpace := t.leadingSpace } :: tail
              | [] => if adjacent then [{ t with placemarker := true }] else []
            finish chunk remaining
        | [] => throw .InvalidVAOpt
      else if isPunct "##" t then throw .InvalidPasteOperand
      else
        let adjacent := rest.head?.any (isPunct "##")
        let arg := tokenName t >>= lookupParam params (if adjacent || pasteNext then raw else expanded)
        let chunk := match arg with
          | none => [t]
          | some [] => if adjacent || pasteNext then [{ t with placemarker := true }] else []
          | some (first :: tail) => { first with leadingSpace := t.leadingSpace } :: tail
        finish chunk rest
 termination_by fuel

-- Definition-time constraints for replacement lists (top-level or VA_OPT content).
partial def validateReplacement (tokens : List PPToken) (params : List String) (variadic : Bool) (insideVAOpt : Bool := false)
    : Except PreprocessorError Unit := do
  if tokens.head?.any (isPunct "##") || tokens.getLast?.any (isPunct "##") then
    throw (if insideVAOpt then .InvalidVAOpt else .InvalidPasteOperand)
  let rec loop (remaining : List PPToken) (previousHash : Bool) : Except PreprocessorError Unit := do
    match remaining with
    | [] => pure ()
    | t :: rest =>
      if isPunct "##" t then
        loop rest false
      else if isPunct "#" t then
        match rest with
        | operand :: tail =>
          if tokenName operand == some "__VA_OPT__" then
            match rest with
            | opener :: afterOpen =>
              if !isPunct "(" opener then throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
              match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
              | none => throw .InvalidVAOpt
              | some (_, _, remaining) => loop remaining false
            | [] => throw .InvalidVAOpt
          else if !(tokenName operand).any (fun n => params.contains n || n == "__VA_ARGS__" || n == "__VA_OPT__") then
            throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
          if previousHash then throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
          loop tail false
        | [] => throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
      else if tokenName t == some "__VA_ARGS__" then
        if !variadic then throw .InvalidVAArgsUse else loop rest false
      else if tokenName t == some "__VA_OPT__" then
        if !variadic || insideVAOpt then throw .InvalidVAOpt
        match rest with
        | opener :: afterOpen =>
          if !isPunct "(" opener then throw .InvalidVAOpt
          match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
          | none => throw .InvalidVAOpt
          | some (pieces, _, remaining') =>
            let content := joinArguments pieces
            validateReplacement content params variadic true
            loop remaining' false
        | [] => throw .InvalidVAOpt
      else loop rest false
  loop tokens false

--
def parseMacroParamsTail (params : List String) (tokens : List PPToken)
    : Except PreprocessorError (List String × Bool × List PPToken) :=
  match tokens with
  | [] => .error .InvalidFunctionLikeMacroParameters
  | t :: rest =>
    if isPunct ")" t then .ok (params, false, rest)
    else if isPunct "," t then
      match rest with
      | next :: tail =>
        if isPunct "..." next then
          match tail with
          | close :: remaining =>
            if isPunct ")" close then .ok (params, true, remaining)
            else .error .InvalidFunctionLikeMacroParameters
          | [] => .error .InvalidFunctionLikeMacroParameters
        else
          match tokenName next with
          | some name =>
            if name == "__VA_ARGS__" || name == "__VA_OPT__" then .error .InvalidVAArgsUse
            else if params.contains name then .error (.DuplicateMacroParameter name)
            else parseMacroParamsTail (params ++ [name]) tail
          | none => .error .InvalidFunctionLikeMacroParameters
      | [] => .error .InvalidFunctionLikeMacroParameters
    else .error .InvalidFunctionLikeMacroParameters

def parseMacroParams (tokens : List PPToken)
    : Except PreprocessorError (List String × Bool × List PPToken) :=
  match tokens with
  | [] => .error .InvalidFunctionLikeMacroParameters
  | t :: rest =>
    if isPunct ")" t then .ok ([], false, rest)
    else if isPunct "..." t then
      match rest with
      | close :: remaining =>
        if isPunct ")" close then .ok ([], true, remaining)
        else .error .InvalidFunctionLikeMacroParameters
      | [] => .error .InvalidFunctionLikeMacroParameters
    else
      match tokenName t with
      | some name =>
        if name == "__VA_ARGS__" || name == "__VA_OPT__" then .error .InvalidVAArgsUse
        else parseMacroParamsTail [name] rest
      | none => .error .InvalidFunctionLikeMacroParameters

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
              if name == "__VA_ARGS__" || name == "__VA_OPT__" then
                .error .InvalidVAArgsUse
              else match afterName with
              | lparen :: bodyStart =>
                let adjacent := nameToken.token.offset +
                  nameToken.token.text.length == lparen.token.offset

                if isPunct "(" lparen && adjacent then
                  match parseMacroParams bodyStart with
                  | .error err => .error err
                  | .ok (params, variadic, body) =>
                    match validateReplacement body params variadic with
                    | .error err => .error err
                    | .ok () => .ok (some (name, if variadic then .variadic params body else .functionLike params body))
                else
                  match validateReplacement afterName [] false with
                  | .error err => .error err
                  | .ok () => .ok (some (name, .objectLike afterName))
              | [] =>
                .ok (some (name, .objectLike []))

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
    let hadLeadingSpace := (skipHorizontalWhitespace input.chars).1 > 0 || tokens.reverse.head?.any (·.trailingSpace)
    let input := skipWhitespaceInput input

    match input.chars with
    | [] =>
      .ok (tokens, input, true)
    | '\n' :: rest =>
      let tokens := match tokens.reverse with
        | previous :: before => { previous with trailingSpace := true } :: before |>.reverse
        | [] => []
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
          leadingSpace := hadLeadingSpace
        }
        collectLineTokens fuel tokenizer next
          (tokens ++ [ppToken])

--
structure MacroExpansionLimits where
  maxSteps : Nat := 100000
  maxOutputTokens : Nat := 1000000
  maxTokenChars : Nat := 1048576
  deriving Repr, BEq

def defaultMacroExpansionLimits : MacroExpansionLimits := {}
def macroExpansionFuel : Nat := defaultMacroExpansionLimits.maxSteps

--
-- A parameter adjacent to # or ## is substituted raw, not prescanned.
def needsArgumentPrescan (name : String) (body : List PPToken)
    (previousRaw : Bool := false) : Bool :=
  match body with
  | [] => false
  | t :: rest =>
    (tokenName t == some name && !previousRaw && !(rest.head?.any (isPunct "##"))) ||
      needsArgumentPrescan name rest (isPunct "#" t || isPunct "##" t)

-- Resolve callable macros before entering the expansion loop.
def expandableMacro (env : MacroEnv) (token : PPToken) (rest : List PPToken)
    : Option (String × MacroDef) := do
  let name ← tokenName token
  if token.hideset.contains name then none else do
    let definition ← lookupMacro env name
    match definition with
    | .objectLike _ => some (name, definition)
    | _ => if rest.head?.any (isPunct "(") then some (name, definition) else none

def bindMacroArguments (name : String) (params : List String) (variadic : Bool)
    (args : List (List PPToken)) : Except PreprocessorError (List String × List (List PPToken)) := do
  let args := if args.isEmpty && params.length == 1 then [[]] else args
  if variadic then
    if args.length < params.length then throw (.MacroArgumentCountMismatch name)
    return (params ++ ["__VA_ARGS__"], args.take params.length ++ [joinArguments (args.drop params.length)])
  if args.length != params.length then throw (.MacroArgumentCountMismatch name)
  return (params, args)

def expandTokensChecked (fuel : Nat) (env : MacroEnv) (tokens : List PPToken)
    : Except PreprocessorError (List PPToken) :=
  match fuel with
  | 0 => .error .MacroExpansionLimitExceeded
  | fuel + 1 => do
    if tokens.length > defaultMacroExpansionLimits.maxOutputTokens then throw .MacroOutputLimitExceeded
    let token :: rest := tokens | return []
    if token.token.text.length > defaultMacroExpansionLimits.maxTokenChars then throw .MacroTokenLengthExceeded
    let some (name, definition) := expandableMacro env token rest |
      return token :: (← expandTokensChecked fuel env rest)
    match definition with
    | .objectLike body =>
      let replacement ← substituteChecked (body.length + 1) [] [] [] body
      let replacement := replacement.filter (fun t => !t.placemarker)
      expandTokensChecked fuel env (markTokens (addNames token.hideset [name]) replacement ++ rest)
    | .functionLike params body | .variadic params body =>
      let variadic := match definition with | .variadic _ _ => true | _ => false
      let afterOpen := rest.drop 1
      let some (args, closeParen, remaining) :=
        parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen |
        throw (.UnclosedMacroInvocation name)
      let (names, rawArgs) ← bindMacroArguments name params variadic args
      let mut expandedArgs := []
      for (param, arg) in names.zip rawArgs do
        let needed := needsArgumentPrescan param body ||
          (param == "__VA_ARGS__" && body.any (fun t => tokenName t == some "__VA_OPT__"))
        let expanded ← if needed then expandTokensChecked fuel env arg else pure arg
        expandedArgs := expandedArgs ++ [expanded]
      let replacement ← substituteChecked (body.length + 1) names rawArgs expandedArgs body
      let replacement := replacement.filter (fun t => !t.placemarker)
      let hide := addNames (hideIntersect token.hideset closeParen.hideset) [name]
      let replacement := markTokens hide replacement
      let replacement := match replacement, remaining with
        | first :: tail, next :: _ => { first with leadingSpace := next.leadingSpace || first.leadingSpace } :: tail
        | _, _ => replacement
      expandTokensChecked fuel env (replacement ++ remaining)
 termination_by fuel
 decreasing_by all_goals omega

--
def tokensToPP (tokens : List Token) : List PPToken :=
  tokens.map fun t =>
    { token := t, hideset := [] }

--
def expand
  (fuel : Nat)
  (env : MacroEnv)
  (tokens : List Token)
  : Except PreprocessorError (List Token) := do
  let expanded ← expandTokensChecked fuel env (tokensToPP tokens)
  pure (expanded.map fun t => t.token)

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
        match lookupMacro env name with
        | some prior =>
          if !compatibleMacro prior macroDef then .error (.IncompatibleMacroRedefinition name)
          else do
            let expanded ← expandTokensChecked macroExpansionFuel env pending
            let nextOutput := output ++ expanded
            let nextEnv := setMacro env name macroDef
            if eof then .ok nextOutput else processLines fuel input next nextEnv [] nextOutput
        | none => do
          let expanded ← expandTokensChecked macroExpansionFuel env pending
          let nextOutput := output ++ expanded
          let nextEnv := setMacro env name macroDef
          if eof then .ok nextOutput else processLines fuel input next nextEnv [] nextOutput

      | .ok none =>
        -- Each logical line boundary contributes whitespace, even without indentation.
        let line := if pending.isEmpty then line else
          match line with
          | [] => []
          | first :: rest => { first with leadingSpace := true } :: rest
        let nextPending := pending ++ line

        if eof then
          match expandTokensChecked macroExpansionFuel env nextPending with
          | .error err => .error err
          | .ok expanded => .ok (output ++ expanded)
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
