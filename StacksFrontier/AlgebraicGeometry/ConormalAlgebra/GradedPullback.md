# Pullback of a graded algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.ConormalAlgebra.GradedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Definition and formulas

For a morphism of schemes `g : Z ⟶ X` and a sheaf A of `ℤ`-graded `𝒪_X`-algebras (the library's `SheafOfModules.GradedAlgebra`), `Stacks.Conormal.gradedPullback` is a graded algebra sheaf on Z. Its piece of degree n is `g^*A_n` (`gradedPullback_piece`). Over `g⁻¹U`, the pullbacks of homogeneous sections multiply to the pullback of their product (`gradedPullback_mul_pullbackSection`), and the unit is the pullback of the unit over U (`gradedPullback_one_eval`).

## Proof

`Stacks.Conormal.pullbackSection_self` identifies pullback of sections to the entire inverse image with evaluation of the adjunction unit. The formulas then follow from the graded pullback multiplication and unit on ringed spaces. The quasi-coherence and vanishing statements for the pieces that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ConormalAlgebra/GradedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Conormal.gradedPullback_isQuasicoherent`, `Stacks.Conormal.gradedPullback_isZero`, `Stacks.Conormal.gradedPullback_mul_comm`, `Stacks.Conormal.gradedPullback_negative_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
