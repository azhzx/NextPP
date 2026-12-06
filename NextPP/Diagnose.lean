inductive PreprocessorError where
  | ExpectedToken
  | TokenizationFuelExhausted
  | IncompletePreprocessingDirective
  | InvalidFunctionLikeMacroParameters
  | MacroNameMustBeAnIdentifier
  | UnsupportedDirectives
  | DefineRequiresAMacroName
  | PreprocessorFuelExhausted
  | InvalidStringizeOperand
  | InvalidPasteOperand
  | DuplicateMacroParameter (name : String)
  | InvalidVAArgsUse
  | IncompatibleMacroRedefinition (name : String)
  | PasteDidNotProduceOneToken (spelling : String)
  | MacroArgumentCountMismatch (macroName : String)
  | InvalidVariadicMacroDefinition
  | InvalidVAOpt
  | MacroExpansionLimitExceeded
  | MacroOutputLimitExceeded
  | MacroTokenLengthExceeded
  | MacroReplacementLimitExceeded
  | UnsupportedPreprocessorToken (spelling : String)
  | UnclosedMacroInvocation (name : String)
  deriving Repr, BEq
