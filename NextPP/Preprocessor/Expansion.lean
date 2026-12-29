import NextPP.Preprocessor.Definition
import NextPP.Preprocessor.LineTokens

structure MacroExpansionLimits where
  maxSteps : Nat := 100000
  maxOutputTokens : Nat := 1000000
  maxTokenChars : Nat := 1048576
  deriving Repr, BEq

def defaultMacroExpansionLimits : MacroExpansionLimits := {}
def macroExpansionFuel : Nat := defaultMacroExpansionLimits.maxSteps

--
-- A parameter adjacent to # or ## is substituted raw, not prescanned.
def needsArgumentPrescan
    (parameterName : String)
    (replacement : List PPToken)
    (previousRaw : Bool := false)
    : Bool :=
  match replacement with
  | [] => false
  | token :: rest =>
      let isOrdinaryUse :=
        tokenName token == some parameterName &&
          !previousRaw &&
          !(rest.head?.any (isPunct "##"))
      isOrdinaryUse ||
        needsArgumentPrescan parameterName rest
          (isPunct "#" token || isPunct "##" token)

-- Resolve callable macros before entering the expansion loop.
def expandableMacro
    (env : MacroEnv)
    (token : PPToken)
    (remaining : List PPToken)
    : Option (String × MacroDef) := do
  let name ← tokenName token
  if token.hideset.contains name then
    none
  else do
    let definition ← lookupMacro env name
    match definition with
    | .objectLike _ =>
        some (name, definition)
    | .functionLike _ _ | .variadic _ _ =>
        if remaining.head?.any (isPunct "(") then
          some (name, definition)
        else
          none

def bindMacroArguments
    (macroName : String)
    (parameters : List String)
    (isVariadic : Bool)
    (arguments : List (List PPToken))
    : Except PreprocessorError (List String × List (List PPToken)) := do
  let arguments :=
    if arguments.isEmpty && parameters.length == 1 then
      [[]]
    else
      arguments

  if isVariadic then
    if arguments.length < parameters.length then
      throw (.MacroArgumentCountMismatch macroName)

    let fixedArguments := arguments.take parameters.length
    let variableArguments := joinArguments (arguments.drop parameters.length)
    return (parameters ++ ["__VA_ARGS__"], fixedArguments ++ [variableArguments])

  if arguments.length != parameters.length then
    throw (.MacroArgumentCountMismatch macroName)

  return (parameters, arguments)

def parseFunctionInvocation
    (name : String)
    (afterOpen : List PPToken)
    : Except PreprocessorError (List (List PPToken) × PPToken × List PPToken) :=
  match parseMacroArgs (afterOpen.length + 1) 0 [] [] afterOpen with
  | some invocation => .ok invocation
  | none => .error (.UnclosedMacroInvocation name)

def argumentNeedsPrescan (name : String) (body : List PPToken) : Bool :=
  needsArgumentPrescan name body ||
    (name == "__VA_ARGS__" && body.any (fun token => tokenName token == some "__VA_OPT__"))

def replaceObjectMacro
    (name : String)
    (invocation : PPToken)
    (body remaining : List PPToken)
    : Except PreprocessorError (List PPToken) := do
  let replacement ← substituteChecked (body.length + 1) [] [] [] body
  let replacement := replacement.filter (fun token => !token.placemarker)
  let hideset := addNames invocation.hideset [name]
  return markTokens hideset replacement ++ remaining

def replaceFunctionMacro
    (name : String)
    (invocation closingParen : PPToken)
    (remaining : List PPToken)
    (names : List String)
    (rawArgs expandedArgs : List (List PPToken))
    (body : List PPToken)
    : Except PreprocessorError (List PPToken) := do
  let replacement ← substituteChecked (body.length + 1) names rawArgs expandedArgs body
  let replacement := replacement.filter (fun token => !token.placemarker)
  let invocationHideset :=
    addNames (hideIntersect invocation.hideset closingParen.hideset) [name]
  let replacement := markTokens invocationHideset replacement
  let replacement :=
    match replacement, remaining with
    | first :: rest, next :: _ =>
        { first with leadingSpace := next.leadingSpace || first.leadingSpace } :: rest
    | _, _ => replacement
  return replacement ++ remaining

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
      let nextTokens ← replaceObjectMacro name token body rest
      expandTokensChecked fuel env nextTokens
    | .functionLike params body | .variadic params body =>
      let variadic :=
        match definition with
        | .variadic _ _ => true
        | _ => false
      let afterOpen := rest.drop 1
      let (args, closeParen, remaining) ← parseFunctionInvocation name afterOpen
      let (names, rawArgs) ← bindMacroArguments name params variadic args
      let mut expandedArgs := []
      for (param, arg) in names.zip rawArgs do
        let expanded ←
          if argumentNeedsPrescan param body then
            expandTokensChecked fuel env arg
          else
            pure arg
        expandedArgs := expandedArgs ++ [expanded]
      let nextTokens ←
        replaceFunctionMacro name token closeParen remaining names rawArgs expandedArgs body
      expandTokensChecked fuel env nextTokens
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
