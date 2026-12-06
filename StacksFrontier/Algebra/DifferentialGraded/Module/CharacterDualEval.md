# Evaluation into the double graded character dual

Module `StacksFrontier.Algebra.DifferentialGraded.Module.CharacterDualEval`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right DG A-module M, its graded character dual into ℚ/ℤ is a left DG A-module, and the dual of that module is right again. The map `DifferentialGradedModule.dualEval` sends x to the character λ ↦ λ(x) of the graded dual (`CharacterDual.evalChar`). It respects grading, the right action and the differential. The degree claim follows because a homogeneous x of degree n can be detected only by dual characters of degree −n.

For differential compatibility, `dualChar_d_eq` checks homogeneous x of degree n and λ of degree m. The differential of the first dual and the sign from dualizing a second time give the factor −(−1)ᵐ⁺ⁿ. A nonzero value on d(x) requires −m=n+1, where the factor is +1; otherwise the character kills d(x). Additivity extends this to all inputs.

`CharacterDual.extendChar` extends characters of a given degree piece by zero. In the proof of `dualEval_injective` (through `evalChar_ne_zero`), a nonzero element has some nonzero homogeneous component; choose a character into ℚ/ℤ detecting that component and extend it by zero. Thus the evaluation map is injective. No surjectivity or reflexivity is asserted. The module docstring also announces the identification of the degree-n part of the dual with the character module of M⁻ⁿ; only the extension by zero is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/CharacterDualEval.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 30 are kept. The 7 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.CharacterDual.dualChar_action`, `DifferentialGradedModule.CharacterDual.dualChar_mem`, `DifferentialGradedModule.CharacterDual.dualPieceEquiv`, `DifferentialGradedModule.CharacterDual.dualPieceRestrict`, `DifferentialGradedModule.CharacterDual.dualPieceRestrict_apply`, `DifferentialGradedModule.CharacterDual.dualPieceRestrict_injective`, `DifferentialGradedModule.CharacterDual.dualPieceRestrict_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
