import NextPP.Preprocessor.Expansion

def InertStream (env : MacroEnv) : List PPToken → Prop
  | [] => True
  | token :: rest =>
      expandableMacro env token rest = none ∧ InertStream env rest

theorem hiddenMacro_not_expandable
    (env : MacroEnv) (token : PPToken) (rest : List PPToken) (name : String)
    (tokenNameIs : tokenName token = some name)
    (hidden : name ∈ token.hideset) :
    expandableMacro env token rest = none := by
  simp [expandableMacro, tokenNameIs, hidden]

theorem functionMacro_requires_openParen
    (env : MacroEnv) (token : PPToken) (rest : List PPToken)
    (name : String) (params : List String) (body : List PPToken)
    (tokenNameIs : tokenName token = some name)
    (notHidden : name ∉ token.hideset)
    (definition : lookupMacro env name = some (.functionLike params body))
    (notInvocation : rest.head?.any (isPunct "(") = false) :
    expandableMacro env token rest = none := by
  simp [expandableMacro, tokenNameIs, notHidden, definition, notInvocation]

theorem expandTokensChecked_inert
    (fuel : Nat) (env : MacroEnv) (tokens : List PPToken)
    (fuelBound : tokens.length < fuel)
    (outputBound : tokens.length ≤ defaultMacroExpansionLimits.maxOutputTokens)
    (tokenBound : ∀ token ∈ tokens,
      token.token.text.length ≤ defaultMacroExpansionLimits.maxTokenChars)
    (inert : InertStream env tokens) :
    expandTokensChecked fuel env tokens = .ok tokens := by
  induction tokens generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp [expandTokensChecked]
          rfl
  | cons token rest inductionHypothesis =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have restFuel : rest.length < fuel := by
            simp at fuelBound
            omega
          have restOutput : rest.length ≤ defaultMacroExpansionLimits.maxOutputTokens := by
            simp at outputBound
            omega
          have restToken : ∀ candidate ∈ rest,
              candidate.token.text.length ≤ defaultMacroExpansionLimits.maxTokenChars := by
            intro candidate member
            exact tokenBound candidate (List.mem_cons_of_mem token member)
          rcases inert with ⟨headInert, tailInert⟩
          have tokenLengthBound :
              token.token.text.length ≤ defaultMacroExpansionLimits.maxTokenChars :=
            tokenBound token (by simp)
          have outputLengthBound :
              rest.length + 1 ≤ defaultMacroExpansionLimits.maxOutputTokens := by
            simpa using outputBound
          have outputCheck' :
              ¬ defaultMacroExpansionLimits.maxOutputTokens < rest.length + 1 :=
            Nat.not_lt_of_ge outputLengthBound
          have tokenCheck :
              ¬ defaultMacroExpansionLimits.maxTokenChars < token.token.text.length :=
            Nat.not_lt_of_ge tokenLengthBound
          simp [expandTokensChecked, outputCheck', tokenCheck, headInert,
            inductionHypothesis fuel restFuel restOutput restToken tailInert]
          rfl
