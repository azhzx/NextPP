import NextPP.Token
import NextPP.Diagnose

structure DFA (σ : Type) where
  start : σ
  step : σ -> Char -> Option σ
  accept : σ -> Bool


inductive IntState where
  | Start
  | Digits
  deriving Repr, BEq


def IntDFA : DFA IntState where
  start := .Start

  step
    | .Start, c =>
      if c.isDigit then some .Digits else none
    | .Digits, c =>
      if c.isDigit then some .Digits else none

  accept
    | .Start => false
    | .Digits => true


inductive IdentState where
  | Start
  | Body
  deriving Repr, BEq


def IdentDFA : DFA IdentState where
  start := .Start

  step
    | .Start, c =>
      if c.isAlpha || c == '_' then some .Body else none

    | .Body, c =>
      if c.isAlpha || c.isDigit || c == '_' then
        some .Body
      else
        none

  accept
    | .Start => false
    | .Body => true


def munch {σ : Type}
  (dfa : DFA σ)
  (state : σ)
  (matched : List Char)
  (chars : List Char)
  (last : Option (List Char × List Char))

  : Option (List Char × List Char) :=

  match chars with
  | [] =>
    if dfa.accept state then
      some (matched, [])
    else
      last

  | c :: rest =>
    match dfa.step state c with
    | none =>
      if dfa.accept state then
        some (matched, c :: rest)
      else
        last

    | some nextState =>
      let nextMatched := matched ++ [c]

      let nextAccepted :=
        if dfa.accept nextState then
          some (nextMatched, rest)
        else
          last

      munch dfa nextState nextMatched rest nextAccepted



def takeWhileChars
  (chars : List Char)
  (f : Char -> Bool)
  : List Char × List Char :=

  match chars with
  | [] => ([], [])
  | c :: rest =>
    if f c then
      let (matched, remaining) := takeWhileChars rest f
      (c :: matched, remaining)
    else
      ([], chars)


def scanPPNumber
  (matched : List Char)
  (chars : List Char)
  (prev : Char)
  : List Char × List Char :=

  match chars with
  | [] => (matched, [])

  | c :: rest =>
    if c.isAlpha || c.isDigit || c == '_' || c == '.' then
      scanPPNumber (matched ++ [c]) rest c

    else if (c == '+' || c == '-') &&
        (prev == 'e' || prev == 'E' || prev == 'p' || prev == 'P') then
      scanPPNumber (matched ++ [c]) rest c

    else
      (matched, chars)

def scanAfterQuoted
  (quote : Char) -- `"` or `'`
  (matched : List Char)
  (chars : List Char)

  -- matched × rest
  : Option (List Char × List Char) :=

  match chars with
  | [] => none
  | '\\' :: [] => none

  | '\\' :: next :: rest =>
    scanAfterQuoted quote (matched ++ ['\\', next]) rest

  | c :: rest =>
    if c == quote then
      some (matched ++ [c], rest)
    else if c == '\n' then
      none
    else
      scanAfterQuoted quote (matched ++ [c]) rest


def startswith : List Char -> List Char -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && startswith as bs


theorem startswith_refl (xs : List Char) :
  startswith xs xs = true
:= by
  match xs with
  | [] =>
    simp [startswith]
  | x :: xs =>
    simp [startswith]
    exact startswith_refl xs

theorem startswith_append (xs : List Char) (ys : List Char) :
  startswith xs (xs ++ ys) = true
:= by
  match xs with
  | [] =>
    simp [startswith]
  | x :: xs =>
    simp [startswith]
    exact startswith_append xs ys


def punctuators : List String := [
  "%:%:",
  ">>=", "<<=", "...",
  "->", "++", "--",
  "<<", ">>", "<=", ">=",
  "==", "!=", "&&", "||",
  "*=", "/=", "%=", "+=", "-=",
  "&=", "^=", "|=",
  "##",
  "<:", ":>", "<%", "%>", "%:",
  "[", "]", "(", ")", "{", "}",
  ".", "&", "*", "+", "-",
  "~", "!", "/", "%", "<", ">",
  "^", "|", "?", ":", ";", "=",
  ",", "#"
]


def findPunctuator
  (chars : List Char)
  : Option (List Char × List Char) :=

  let rec search (candidates : List String): Option (List Char × List Char) :=
    match candidates with
    | [] => none
    | candidate :: rest =>
      let candidateChars := candidate.toList
      if startswith candidateChars chars then
        some (candidateChars, chars.drop candidateChars.length)
      else
        search rest

  termination_by candidates.length

  search punctuators



structure LexerInput where
  chars : List Char
  offset : Nat
  fileid : Nat


def makeToken
  (type : TokenType)
  (matched : List Char)
  (input : LexerInput)
  : Token :=
  {
    type := type
    text := matched
    offset := input.offset
    fileid := input.fileid
  }


def nextInput
  (remaining : List Char)
  (matched : List Char)
  (input : LexerInput)
  : LexerInput :=

  {
    chars := remaining
    offset := input.offset + matched.length
    fileid := input.fileid
  }

--
def lex (input : LexerInput)
  : Except PreprocessorError (Option (Token × LexerInput)) :=

  match input.chars with
  | [] =>
    .ok none

  | c :: rest =>

    -- number
    if c.isDigit then

      match IntDFA.step IntDFA.start c with
      | none =>
        .error .ExpectedToken

      | some state =>
        match munch IntDFA state [c] rest (if IntDFA.accept state then some ([c], rest) else none) with

        | none =>
          .error .ExpectedToken

        | some (matched, remaining) =>
          let token := makeToken .PPNumber matched input
          let next := nextInput remaining matched input
          .ok (some (token, next))

    -- ident
    else if c.isAlpha || c == '_' then

      match IdentDFA.step IdentDFA.start c with
      | none =>
        .error .ExpectedToken

      | some state =>
        match munch IdentDFA state [c] rest (if IdentDFA.accept state then some ([c], rest) else none) with

        | none =>
          .error .ExpectedToken

        | some (matched, remaining) =>
          let token := makeToken .Ident matched input
          let next := nextInput remaining matched input
          .ok (some (token, next))

    -- string
    else if c == '"' then

      match scanAfterQuoted '"' [c] rest with
      | none =>
        .error .ExpectedToken

      | some (matched, remaining) =>
        let token := makeToken .StringLiteral matched input
        let next := nextInput remaining matched input
        .ok (some (token, next))

    -- string
    else if c == '\'' then

      match scanAfterQuoted '\'' [c] rest with
      | none => .error .ExpectedToken
      | some (matched, remaining) =>
        let token := makeToken .CharLiteral matched input
        let next := nextInput remaining matched input
        .ok (some (token, next))

    -- pp number
    else if c == '.' then

      match rest with
      | next :: _ =>
        if next.isDigit then
          let (matched, remaining) :=
            scanPPNumber [c] rest c

          let token := makeToken .PPNumber matched input
          let next := nextInput remaining matched input
          .ok (some (token, next))
        else
          match findPunctuator input.chars with
          | none => .error .ExpectedToken
          | some (matched, remaining) =>
            let token := makeToken .Punctuator matched input
            let next := nextInput remaining matched input
            .ok (some (token, next))

      | [] =>
        match findPunctuator input.chars with
        | none => .error .ExpectedToken
        | some (matched, remaining) =>
          let token := makeToken .Punctuator matched input
          let next := nextInput remaining matched input
          .ok (some (token, next))

    -- punctuator
    else

      match findPunctuator input.chars with
      | none => .error .ExpectedToken
      | some (matched, remaining) =>
        let token := makeToken .Punctuator matched input
        let next := nextInput remaining matched input
        .ok (some (token, next))
