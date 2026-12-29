import NextPP.Preprocessor.TokenOps

theorem lookupMacro_setMacro_same
    (env : MacroEnv) (name : String) (definition : MacroDef) :
    lookupMacro (setMacro env name definition) name = some definition := by
  simp [setMacro, lookupMacro]

theorem lookupMacro_filter_ne
    (env : MacroEnv) (name query : String) (different : query ≠ name) :
    lookupMacro (env.filter (fun entry => !(decide (entry.1 = name)))) query =
      lookupMacro env query := by
  induction env with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
    rcases entry with ⟨entryName, definition⟩
    by_cases matchesName : entryName = name
    · subst entryName
      have nameDifferent : name ≠ query := Ne.symm different
      simpa [List.filter, lookupMacro, nameDifferent] using inductionHypothesis
    · by_cases matchesQuery : entryName = query
      · subst entryName
        simp [List.filter, lookupMacro, matchesName]
      · simp [List.filter, lookupMacro, matchesName, matchesQuery, inductionHypothesis]

theorem lookupMacro_setMacro_other
    (env : MacroEnv) (name query : String) (definition : MacroDef)
    (different : query ≠ name) :
    lookupMacro (setMacro env name definition) query = lookupMacro env query := by
  have nameDifferent : name ≠ query := Ne.symm different
  simp [setMacro, lookupMacro, nameDifferent,
    lookupMacro_filter_ne env name query different]

theorem hideIntersect_mem_iff
    (left right : List String) (name : String) :
    name ∈ hideIntersect left right ↔ name ∈ left ∧ name ∈ right := by
  simp [hideIntersect, List.mem_filter]

theorem markToken_preserves_token (names : List String) (token : PPToken) :
    (markToken names token).token = token.token := rfl

theorem markToken_hideset (names : List String) (token : PPToken) :
    (markToken names token).hideset = addNames token.hideset names := rfl

theorem sameReplacement_refl (tokens : List PPToken) :
    sameReplacement tokens tokens = true := by
  simp [sameReplacement]

theorem compatibleMacro_refl (definition : MacroDef) :
    compatibleMacro definition definition = true := by
  cases definition <;> simp [compatibleMacro, sameReplacement_refl]
