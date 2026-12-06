import NextPP.Spec.C23MacroTests

-- __VA_OPT__ is a parameter for stringizing: its sequence is stringized,
-- and an empty sequence contributes no spelling.
#guard checkedSpellings (expandTokensChecked 100
    [("S", .variadic [] [punct "#", ident "__VA_OPT__", punct "(", ident "a", punct ")"])]
    [ident "S", punct "(", punct ")"]) == some ["\"\""]
#guard checkedSpellings (expandTokensChecked 100
    [("S", .variadic [] [punct "#", ident "__VA_OPT__", punct "(", ident "a", punct ")"])]
    [ident "S", punct "(", ident "v", punct ")"]) == some ["\"a\""]

-- VA_OPT beside ## supplies a placemarker when absent, and its contents
-- participate normally in token pasting when present.
#guard checkedSpellings (expandTokensChecked 100
    [("L", .variadic [] [ident "pre", punct "##", ident "__VA_OPT__", punct "(", ident "a", punct ")"])]
    [ident "L", punct "(", punct ")"]) == some ["pre"]
#guard checkedSpellings (expandTokensChecked 100
    [("L", .variadic [] [ident "pre", punct "##", ident "__VA_OPT__", punct "(", ident "a", punct ")"])]
    [ident "L", punct "(", ident "x", punct ")"]) == some ["prea"]
#guard checkedSpellings (expandTokensChecked 100
    [("R", .variadic [] [ident "__VA_OPT__", punct "(", ident "a", punct ")", punct "##", ident "post"])]
    [ident "R", punct "(", punct ")"]) == some ["post"]
#guard checkedSpellings (expandTokensChecked 100
    [("R", .variadic [] [ident "__VA_OPT__", punct "(", ident "a", punct ")", punct "##", ident "post"])]
    [ident "R", punct "(", ident "x", punct ")"]) == some ["apost"]
#guard checkedSpellings (expandTokensChecked 100
    [("B", .variadic [] [ident "left", punct "##", ident "__VA_OPT__", punct "(", ident "a", punct ")", punct "##", ident "right"])]
    [ident "B", punct "(", punct ")"]) == some ["leftright"]
#guard checkedSpellings (expandTokensChecked 100
    [("B", .variadic [] [ident "left", punct "##", ident "__VA_OPT__", punct "(", ident "a", punct ")", punct "##", ident "right"])]
    [ident "B", punct "(", ident "x", punct ")"]) == some ["leftaright"]
#guard checkedSpellings (expandTokensChecked 100
    [("CAT", .functionLike ["x", "y"] [ident "x", punct "##", ident "y"])]
    [ident "CAT", punct "(", ident "a", punct ",", ident "b", punct ")"]) == some ["ab"]

-- Empty VA_OPT is a placemarker when pasted on its left.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] [ident "a", punct "##", ident "__VA_OPT__", punct "(", ident "b", punct ")"])]
    [ident "V", punct "(", punct ")"]) == some ["a"]

-- A right-side placemarker preserves a later paste operator.
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] [ident "a", punct "##", ident "__VA_OPT__", punct "(", ident "b", punct ")", punct "##", ident "c"])]
    [ident "V", punct "(", punct ")"]) == some ["ac"]
#guard checkedSpellings (expandTokensChecked 100
    [("V", .variadic [] [ident "a", punct "##", ident "__VA_OPT__", punct "(", ident "b", punct ")", punct "##", ident "c"])]
    [ident "V", punct "(", ident "x", punct ")"]) == some ["abc"]

-- Parameters inside the VA_OPT replacement sequence remain substitutable.
#guard checkedSpellings (expandTokensChecked 100
    [("P", .variadic ["x"] [ident "__VA_OPT__", punct "(", ident "x", punct ")"])]
    [ident "P", punct "(", ident "fixed", punct ",", ident "yes", punct ")"]) == some ["fixed"]

-- Stringizing an argument through nested macro expansion preserves the
-- whitespace contributed by the formal parameter occurrence.
#guard checkedSpellings (preprocess { filemap := [], tokenizer := lex }
    { chars := "#define S(x) #x\n#define F(x) S(a x)\nF(b)".toList, offset := 0, fileid := 0 }) == some ["\"a b\""]
