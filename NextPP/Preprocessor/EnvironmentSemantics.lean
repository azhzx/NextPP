import NextPP.Preprocessor.Types

inductive MacroLookup : MacroEnv → String → MacroDef → Prop where
  | first (rest : MacroEnv) (name : String) (definition : MacroDef) :
      MacroLookup ((name, definition) :: rest) name definition
  | later (key name : String) (head : MacroDef) (rest : MacroEnv)
      (definition : MacroDef) (different : name ≠ key)
      (tail : MacroLookup rest name definition) :
      MacroLookup ((key, head) :: rest) name definition

theorem lookupMacro_spec
    (env : MacroEnv) (name : String) (definition : MacroDef) :
    lookupMacro env name = some definition ↔ MacroLookup env name definition := by
  induction env with
  | nil =>
    constructor
    · simp [lookupMacro]
    · intro lookup
      cases lookup
  | cons entry rest inductionHypothesis =>
    rcases entry with ⟨key, head⟩
    by_cases matchesName : key = name
    · subst key
      simp [lookupMacro]
      constructor
      · intro equal
        subst definition
        exact MacroLookup.first rest name head
      · intro lookup
        cases lookup with
        | first => rfl
        | later _ _ _ _ _ different _ => exact False.elim (different rfl)
    · have different : name ≠ key := Ne.symm matchesName
      simp [lookupMacro, matchesName]
      rw [inductionHypothesis]
      constructor
      · exact MacroLookup.later key name head rest definition different
      · intro lookup
        cases lookup with
        | first => exact False.elim (matchesName rfl)
        | later _ _ _ _ _ _ tail => exact tail

theorem macroLookup_deterministic
    {env : MacroEnv} {name : String} {left right : MacroDef}
    (leftLookup : MacroLookup env name left)
    (rightLookup : MacroLookup env name right) :
    left = right := by
  induction leftLookup generalizing right with
  | first rest name definition =>
    cases rightLookup with
    | first => rfl
    | later _ _ _ _ _ different _ => exact False.elim (different rfl)
  | later key name head rest definition different tail inductionHypothesis =>
    cases rightLookup with
    | first => exact False.elim (different rfl)
    | later _ _ _ _ _ _ rightTail =>
      exact inductionHypothesis rightTail
