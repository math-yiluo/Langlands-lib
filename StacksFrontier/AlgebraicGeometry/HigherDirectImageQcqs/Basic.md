# The nonpositive degrees of quasi-coherent direct image for qcqs morphisms

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S be quasi-compact and quasi-separated and F a quasi-coherent module on X. `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage_zero`: the degree-zero higher direct image `((Scheme.Modules.pushforward f).rightDerivedPlus 0).obj F` is quasi-coherent, being identified with the direct image f_* F, which is quasi-coherent.

`isQuasicoherent_higherDirectImage_of_forall_pos`: if the higher direct image of F is quasi-coherent in every degree n > 0 (an explicit hypothesis), it is quasi-coherent in every integer degree; negative degrees vanish and degree zero is the result above. The positive degrees themselves are not proved here.

The versions for the ℕ-indexed derived functors and for proper morphisms that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageQcqs/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_of_forall_pos`, `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_of_isProper_of_forall_pos`, `Stacks.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
