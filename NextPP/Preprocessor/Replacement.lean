import NextPP.Preprocessor.MacroArguments

-- Stringizing uses raw spelling; ordinary occurrences use prescanned arguments.
def appendArgumentSpelling
    (state : String × Bool)
    (token : PPToken)
    : String × Bool :=
  let (spelling, previousTrailingSpace) := state
  let needsSpace :=
    !spelling.isEmpty && (token.leadingSpace || previousTrailingSpace)
  let separator := if needsSpace then " " else ""
  (spelling ++ separator ++ tokenText token.token, token.trailingSpace)

def argumentSpelling (argument : List PPToken) : String :=
  (argument.foldl appendArgumentSpelling ("", false)).1

def escapeStringizedSpelling (spelling : String) : String :=
  String.ofList <| spelling.toList.flatMap fun character =>
    if character == '\\' || character == '"' then
      ['\\', character]
    else
      [character]

def stringizeArgument (argument : List PPToken) : PPToken :=
  let spelling := argumentSpelling argument
  let escaped := escapeStringizedSpelling spelling
  {
    token := ⟨.StringLiteral, ("\"" ++ escaped ++ "\"").toList, 0, 0⟩
    hideset := []
  }

def pasteTokens
    (left right : PPToken)
    : Except PreprocessorError PPToken := do
  if left.placemarker then
    return right
  if right.placemarker then
    return left

  let spelling := tokenText left.token ++ tokenText right.token
  let input : LexerInput :=
    { chars := spelling.toList, offset := 0, fileid := left.token.fileid }
  match lex input with
  | .ok (some (token, remaining)) =>
      if remaining.chars.isEmpty then
        return {
          left with
          token := token
          hideset := hideIntersect left.hideset right.hideset
        }
      else
        throw (.PasteDidNotProduceOneToken spelling)
  | _ =>
      throw (.PasteDidNotProduceOneToken spelling)

def substituteChecked
    (fuel : Nat)
    (params : List String)
    (raw expanded : List (List PPToken))
    (body : List PPToken)
    (pasteNext : Bool := false)
    : Except PreprocessorError (List PPToken) := do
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

def validateReplacementFuel
    (fuel : Nat)
    (tokens : List PPToken)
    (params : List String)
    (variadic : Bool)
    (insideVAOpt : Bool)
    : Except PreprocessorError Unit :=
  match fuel with
  | 0 =>
      .error .MacroReplacementLimitExceeded
  | fuel + 1 => do
      if tokens.head?.any (isPunct "##") || tokens.getLast?.any (isPunct "##") then
        throw (if insideVAOpt then .InvalidVAOpt else .InvalidPasteOperand)

      match tokens with
      | [] =>
          pure ()
      | token :: rest =>
          if isPunct "##" token then
            validateReplacementFuel fuel rest params variadic insideVAOpt
          else if isPunct "#" token then
            match rest with
            | [] =>
                throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
            | operand :: tail =>
                if tokenName operand == some "__VA_OPT__" then
                  match tail with
                  | [] =>
                      throw .InvalidVAOpt
                  | opener :: afterOpen =>
                      if !isPunct "(" opener then
                        throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
                      match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
                      | none =>
                          throw .InvalidVAOpt
                      | some (_, _, remaining) =>
                          validateReplacementFuel fuel remaining params variadic insideVAOpt
                else
                  let isStringizableParameter :=
                    (tokenName operand).any fun name =>
                      params.contains name || name == "__VA_ARGS__" || name == "__VA_OPT__"
                  if !isStringizableParameter then
                    throw (if insideVAOpt then .InvalidVAOpt else .InvalidStringizeOperand)
                  validateReplacementFuel fuel tail params variadic insideVAOpt
          else if tokenName token == some "__VA_ARGS__" then
            if !variadic then
              throw .InvalidVAArgsUse
            else
              validateReplacementFuel fuel rest params variadic insideVAOpt
          else if tokenName token == some "__VA_OPT__" then
            if !variadic || insideVAOpt then
              throw .InvalidVAOpt
            else
              match rest with
              | [] =>
                  throw .InvalidVAOpt
              | opener :: afterOpen =>
                  if !isPunct "(" opener then
                    throw .InvalidVAOpt
                  match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
                  | none =>
                      throw .InvalidVAOpt
                  | some (pieces, _, remaining) =>
                      let content := joinArguments pieces
                      validateReplacementFuel fuel content params variadic true
                      validateReplacementFuel fuel remaining params variadic insideVAOpt
          else
            validateReplacementFuel fuel rest params variadic insideVAOpt
termination_by fuel

def validateReplacement
    (tokens : List PPToken)
    (params : List String)
    (variadic : Bool)
    (insideVAOpt : Bool := false)
    : Except PreprocessorError Unit :=
  validateReplacementFuel (tokens.length + 1) tokens params variadic insideVAOpt

--
