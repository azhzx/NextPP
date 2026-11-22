

inductive PreprocessorError where
  | ExpectedToken
  | TokenizationFuelExhausted
  | IncompletePreprocessingDirective
  | InvalidFunctionLikeMacroParameters
  | MacroNameMustBeAnIdentifier
  | UnsupportedDirectives
  | DefineRequiresAMacroName
  | PreprocessorFuelExhausted
  deriving Repr
