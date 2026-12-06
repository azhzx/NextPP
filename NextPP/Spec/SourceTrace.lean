import NextPP.Preprocessor
#eval match collectLineTokens 100 lex { chars := "#define S(x) #x\nS(a   b)".toList, offset := 0, fileid := 0 } [] with
  | .ok (line, _, _) => (line.map fun (p : PPToken) => (tokenText p.token, p.leadingSpace, p.token.offset), parseDefineLine line)
  | .error e => ([], .error e)
#eval preprocess { filemap := [], tokenizer := lex } { chars := "#define S(x) #x\nS(a   b)".toList, offset := 0, fileid := 0 }
