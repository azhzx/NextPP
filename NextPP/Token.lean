--
inductive TokenType where
  | Ident
  | PPNumber
  | CharLiteral
  | StringLiteral
  | Punctuator
  | HeaderName
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

--
structure Token where
  type : TokenType
  text : List Char
  offset : Nat
  fileid: Nat
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited
