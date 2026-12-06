# Comparing a pushout of commutative rings with a tensor product

Module `StacksFrontier.Algebra.Category.Ring.PushoutTensorComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pushout square of commutative rings with arrows `R → A`, `R → B`, `l : A → P` and `r : B → P`, `CommRingCat.pushoutTensorLinearEquiv` gives the canonical `R`-linear equivalence `A ⊗_R B ≃ P`. The `R`-algebra structures are induced by the arrows and, for `P`, by the composite through `A`. The equivalence identifies the given pushout with the tensor-product pushout by the universal property; `pushoutTensorLinearEquiv_tmul` computes `a ⊗ b ↦ l(a) · r(b)`. The result is stated as a linear equivalence, not as an algebra isomorphism. The module docstring also states that a pushout square stays one after raising the universe, and a kernel formula for a pushout along a surjection; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/Ring/PushoutTensorComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `CommRingCat.isPushout_ulift`, `CommRingCat.ker_inr_of_isPushout`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
