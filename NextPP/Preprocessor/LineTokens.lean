import NextPP.Preprocessor.Types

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
private def collectLineTokensRev
  (fuel : Nat)
  (tokenizer : LexerInput -> Except PreprocessorError (Option (Token × LexerInput)))
  (input : LexerInput)
  (lineTokensReversed : List PPToken)
  : Except PreprocessorError (List PPToken × LexerInput × Bool) :=
  match fuel with
  | 0 =>
    .error .TokenizationFuelExhausted
  | fuel + 1 =>
    let hadLeadingSpace :=
      (skipHorizontalWhitespace input.chars).1 > 0 ||
        lineTokensReversed.head?.any (·.trailingSpace)
    let input := skipWhitespaceInput input
    match input.chars with
    | [] =>
      .ok (lineTokensReversed, input, true)
    | '\n' :: rest =>
      let lineTokensReversed :=
        match lineTokensReversed with
        | previous :: before => { previous with trailingSpace := true } :: before
        | [] => []
      .ok (
        lineTokensReversed,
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
        .ok (lineTokensReversed, input, true)
      | .ok (some (token, next)) =>
        let ppToken : PPToken :=
          { token := token, hideset := [], leadingSpace := hadLeadingSpace }
        collectLineTokensRev fuel tokenizer next (ppToken :: lineTokensReversed)
termination_by fuel
decreasing_by omega

def collectLineTokens
    (fuel : Nat)
    (tokenizer : LexerInput -> Except PreprocessorError (Option (Token × LexerInput)))
    (input : LexerInput)
    (tokens : List PPToken)
    : Except PreprocessorError (List PPToken × LexerInput × Bool) := do
  let (lineTokensReversed, next, eof) ←
    collectLineTokensRev fuel tokenizer input tokens.reverse
  return (lineTokensReversed.reverse, next, eof)

--
