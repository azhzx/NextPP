import NextPP.Preprocessor.Types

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

def markTokens (names : List String) (tokens : List PPToken) : List PPToken :=
  tokens.map (markToken names)

--
