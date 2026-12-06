# Pullback and tensor products on stalks

Module `StacksFrontier.AlgebraicGeometry.PullbackTensor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ Y of ringed spaces, the file studies the canonical map from `f^*(A ⊗ B)` to `f^*A ⊗ f^*B` for sheaves of modules A and B on Y. It reduces invertibility of this map to a formula for stalks of pullbacks.

- `tensorStalkEquiv` identifies the stalk of the sheafified tensor product with the tensor product of the stalks over the stalk of the structure sheaf at the point. It sends the germ of a sheafified pure tensor to the tensor of the germs. `tensorStalk_addHom_ext` uses these germs to test equality of additive maps out of the tensor stalk.
- `PullbackStalkFormula` asserts that for every module sheaf G and point x, the stalk of `f^*G` is the scalar extension of G at f(x) along the structure-ring stalk map, via a linear equivalence sending the germ of a section pulled back by the adjunction unit to 1 ⊗ germ(s). `PullbackStalkFormula'` uses Mathlib's stalk module structures. `pullbackStalkFormula_of_mathlib` transports the formula using equality of the library's stalk module structures with Mathlib's.
- `comparison_pullbackUnit_tmul`, which takes no stalk hypothesis, computes the comparison on sections: it sends the pullback-unit image of the sheafified pure tensor x ⊗ y to the sheafification-unit image of the tensor of the pullback-unit images of x and y.
- `isIso_comparison_of_pullbackStalkFormula` proves componentwise invertibility under this condition.

The proof identifies the map on each stalk with the linear equivalence obtained by distributing extension of scalars over tensor products. It checks agreement on germs of pure tensors using the unit formulas, then applies the stalk criterion for isomorphisms of sheaves.

The hypothesis `hf : PullbackStalkFormula f` supplies the normalized pullback-stalk theorem of Tag 0098. The invertibility part of Tag 01CD is conditional on this input here. The spaces, rings, and modules use a common universe. The module docstring also announces the comparison as an isomorphism of bifunctors, which is not in the file.

Stacks Project references are Tag 01CD, Tag 01CB, Tag 0098, and Tag 01CC.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 17 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.isIso_comparisonNatTrans_of_pullbackStalkFormula`, `Stacks.RingedSpace.pullbackTensorIso`, `Stacks.RingedSpace.pullbackTensorIso_hom`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
