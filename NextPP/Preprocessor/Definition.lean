import NextPP.Preprocessor.Replacement

def isReservedMacroParameter (name : String) : Bool :=
  name == "__VA_ARGS__" || name == "__VA_OPT__"

def parseVariadicParameterTail
    (params : List String)
    (tokens : List PPToken)
    : Except PreprocessorError (List String × Bool × List PPToken) :=
  match tokens with
  | closeParen :: remaining =>
      if isPunct ")" closeParen then
        .ok (params, true, remaining)
      else
        .error .InvalidFunctionLikeMacroParameters
  | [] =>
      .error .InvalidFunctionLikeMacroParameters

def parseMacroParamsTail
    (params : List String)
    (tokens : List PPToken)
    : Except PreprocessorError (List String × Bool × List PPToken) :=
  match tokens with
  | [] =>
      .error .InvalidFunctionLikeMacroParameters
  | token :: rest =>
      if isPunct ")" token then
        .ok (params, false, rest)
      else if !isPunct "," token then
        .error .InvalidFunctionLikeMacroParameters
      else
        match rest with
        | [] =>
            .error .InvalidFunctionLikeMacroParameters
        | next :: remaining =>
            if isPunct "..." next then
              parseVariadicParameterTail params remaining
            else
              match tokenName next with
              | none =>
                  .error .InvalidFunctionLikeMacroParameters
              | some name =>
                  if isReservedMacroParameter name then
                    .error .InvalidVAArgsUse
                  else if params.contains name then
                    .error (.DuplicateMacroParameter name)
                  else
                    parseMacroParamsTail (params ++ [name]) remaining

def parseMacroParams
    (tokens : List PPToken)
    : Except PreprocessorError (List String × Bool × List PPToken) :=
  match tokens with
  | [] =>
      .error .InvalidFunctionLikeMacroParameters
  | token :: rest =>
      if isPunct ")" token then
        .ok ([], false, rest)
      else if isPunct "..." token then
        parseVariadicParameterTail [] rest
      else
        match tokenName token with
        | none =>
            .error .InvalidFunctionLikeMacroParameters
        | some name =>
            if isReservedMacroParameter name then
              .error .InvalidVAArgsUse
            else
              parseMacroParamsTail [name] rest

def parseMacroDefinitionAfterName
    (nameToken : PPToken)
    (name : String)
    (afterName : List PPToken)
    : Except PreprocessorError (Option (String × MacroDef)) := do
  match afterName with
  | lparen :: bodyStart =>
      let adjacent :=
        nameToken.token.offset + nameToken.token.text.length == lparen.token.offset
      if isPunct "(" lparen && adjacent then
        let (params, variadic, body) ← parseMacroParams bodyStart
        validateReplacement body params variadic
        let definition :=
          if variadic then
            MacroDef.variadic params body
          else
            MacroDef.functionLike params body
        return some (name, definition)
      else
        validateReplacement afterName [] false
        return some (name, .objectLike afterName)
  | [] =>
      return some (name, .objectLike [])

def parseDefineName
    (tokens : List PPToken)
    : Except PreprocessorError (Option (String × MacroDef)) :=
  match tokens with
  | [] =>
      .error .DefineRequiresAMacroName
  | nameToken :: afterName =>
      match tokenName nameToken with
      | none =>
          .error .MacroNameMustBeAnIdentifier
      | some name =>
          if isReservedMacroParameter name then
            .error .InvalidVAArgsUse
          else
            parseMacroDefinitionAfterName nameToken name afterName

def parseDefineDirective
    (tokens : List PPToken)
    : Except PreprocessorError (Option (String × MacroDef)) :=
  match tokens with
  | [] =>
      .error .IncompletePreprocessingDirective
  | directive :: rest =>
      if tokenName directive != some "define" then
        .error .UnsupportedDirectives
      else
        parseDefineName rest

def parseDefineLine
    (line : List PPToken)
    : Except PreprocessorError (Option (String × MacroDef)) :=
  match line with
  | [] =>
      .ok none
  | hash :: rest =>
      if isPunct "#" hash then
        parseDefineDirective rest
      else
        .ok none
