import NextPP.Spec.C23MacroTests

#guard match expandTokensChecked 100 [("A", .objectLike [ident "B"]), ("B", .objectLike [ident "x"])] [ident "A"] with
  | .ok tokens => spellings tokens == ["x"]
  | .error _ => false

#guard match expandTokensChecked 100 [("ID", .functionLike ["x"] [ident "x"]), ("A", .objectLike [ident "ok"])] [ident "ID", punct "(", ident "A", punct ")"] with
  | .ok tokens => spellings tokens == ["ok"]
  | .error _ => false
