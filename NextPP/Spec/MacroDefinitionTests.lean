import NextPP.Spec.C23MacroTests

#guard match parseDefineLine [punct "#", ident "define", ident "__VA_ARGS__", ident "x"] with
  | .error .InvalidVAArgsUse => true
  | _ => false

#guard match parseDefineLine [punct "#", ident "define", atOffset (ident "F") 0, atOffset (punct "(") 1, ident "__VA_OPT__", punct ")", ident "x"] with
  | .error .InvalidVAArgsUse => true
  | _ => false

#guard match parseDefineLine [punct "#", ident "define", atOffset (ident "F") 0, atOffset (punct "(") 1, ident "x", punct ")", punct "##", ident "x"] with
  | .error .InvalidPasteOperand => true
  | _ => false

#guard match parseDefineLine [punct "#", ident "define", ident "F", punct "(", ident "x", punct ")", ident "x", punct "#", ident "y"] with
  | .error .InvalidStringizeOperand => true
  | _ => false

#guard match parseDefineLine [punct "#", ident "define", ident "F", punct "(", ident "x", punct ")", ident "__VA_OPT__", punct "(", ident "x", punct ")"] with
  | .error .InvalidVAOpt => true
  | _ => false

#guard match parseDefineLine [punct "#", ident "define", ident "F", punct "(", ident "...", punct ")", ident "__VA_OPT__", punct "(", ident "__VA_OPT__", punct "(", ident "x", punct ")", punct ")"] with
  | .error .InvalidVAOpt => true
  | _ => false

#guard match parseDefineLine [punct "#", ident "define", ident "F", punct "(", ident "...", punct ")", ident "__VA_OPT__", punct "(", ident "##", ident "x", punct ")"] with
  | .error .InvalidVAOpt => true
  | _ => false
