import NextPP.Lexer

namespace NextPP


theorem takeWhileChars_reconstruct (chars : List Char) (f : Char → Bool) :
    (takeWhileChars chars f).1 ++ (takeWhileChars chars f).2 = chars := by
  induction chars with
  | nil => simp [takeWhileChars]
  | cons c rest ih =>
    simp only [takeWhileChars]
    split
    · simp [ih]
    · rfl

theorem scanPPNumber_reconstruct
    (matched chars : List Char) (prev : Char) :
    (scanPPNumber matched chars prev).1 ++
      (scanPPNumber matched chars prev).2 = matched ++ chars := by
  induction chars generalizing matched prev with
  | nil => simp [scanPPNumber]
  | cons c rest ih =>
    simp only [scanPPNumber]
    split
    · simp [ih, List.append_assoc]
    · split
      · simp [ih, List.append_assoc]
      · rfl

theorem startswith_refl (xs : List Char) : startswith xs xs = true := by
  induction xs with
  | nil => simp [startswith]
  | cons x xs ih => simp [startswith, ih]

theorem startswith_append (xs ys : List Char) : startswith xs (xs ++ ys) = true := by
  induction xs with
  | nil => simp [startswith]
  | cons x xs ih => simp [startswith, ih]

theorem takeWhileChars_empty_predicate (chars : List Char) :
    takeWhileChars chars (fun _ => false) = ([], chars) := by
  cases chars with
  | nil => rfl
  | cons c rest => simp [takeWhileChars]

theorem takeWhileChars_true_predicate (chars : List Char) :
    takeWhileChars chars (fun _ => true) = (chars, []) := by
  induction chars with
  | nil => rfl
  | cons c rest ih => simp [takeWhileChars, ih]

theorem scanAfterQuoted_empty_input (quote : Char) (matched : List Char) :
    scanAfterQuoted quote matched [] = none := by
  rfl

theorem scanAfterQuoted_trailing_escape (quote : Char) (matched : List Char) :
    scanAfterQuoted quote matched ['\\'] = none := by
  rfl

theorem makeToken_fields
    (type : TokenType) (matched : List Char) (input : LexerInput) :
    (makeToken type matched input).type = type ∧
    (makeToken type matched input).text = matched ∧
    (makeToken type matched input).offset = input.offset ∧
    (makeToken type matched input).fileid = input.fileid := by
  simp [makeToken]

theorem nextInput_fields
    (remaining matched : List Char) (input : LexerInput) :
    (nextInput remaining matched input).chars = remaining ∧
    (nextInput remaining matched input).offset = input.offset + matched.length ∧
    (nextInput remaining matched input).fileid = input.fileid := by
  simp [nextInput]

end NextPP
