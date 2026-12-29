import NextPP.Preprocessor.TokenOps

def commaToken : PPToken :=
  { token := ⟨.Punctuator, [','], 0, 0⟩, hideset := [] }

def joinArguments (args : List (List PPToken)) : List PPToken :=
  match args with
  | [] => []
  | [argument] => argument
  | argument :: next :: rest =>
      argument ++ [commaToken] ++ joinArguments (next :: rest)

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
private def parseMacroArgsReversed
  (fuel : Nat)
  (depth : Nat)
  (currentReversed : List PPToken)
  (argumentsReversed : List (List PPToken))
  (tokens : List PPToken)
  : Option (List (List PPToken) × PPToken × List PPToken) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match tokens with
    | [] => none
    | token :: rest =>
      if isPunct "(" token then
        parseMacroArgsReversed fuel (depth + 1)
          (token :: currentReversed) argumentsReversed rest
      else if isPunct ")" token then
        if depth == 0 then
          let finalArguments :=
            if currentReversed.isEmpty && argumentsReversed.isEmpty then
              []
            else
              (currentReversed :: argumentsReversed).reverse.map List.reverse
          some (finalArguments, token, rest)
        else
          parseMacroArgsReversed fuel (depth - 1)
            (token :: currentReversed) argumentsReversed rest
      else if isPunct "," token && depth == 0 then
        parseMacroArgsReversed fuel depth [] (currentReversed :: argumentsReversed) rest
      else
        parseMacroArgsReversed fuel depth
          (token :: currentReversed) argumentsReversed rest
termination_by fuel

-- Reuse the recursive parser while preserving its historical argument order.
def parseMacroArgs
    (fuel : Nat)
    (depth : Nat)
    (current : List PPToken)
    (args : List (List PPToken))
    (tokens : List PPToken)
    : Option (List (List PPToken) × PPToken × List PPToken) :=
  parseMacroArgsReversed fuel depth current.reverse (args.reverse.map List.reverse) tokens
