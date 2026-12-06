# Additivity of sheaf cohomology

Module `StacksFrontier.AlgebraicGeometry.HighTwistDevissage.AffineFromNegativeTwists`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, an open U and a natural degree n, `Stacks.HighTwistDevissage.additive_hfunctor` gives additivity of the cohomology functor Hⁿ(U,−) on 𝒪_X-modules. It uses the additivity of the degree-n functor in the right derived δ-functor of sections. The conditional reduction of Tag 0EBD, affineness from the vanishing of the cohomology of negative ample twists, and the vanishing results leading to it, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HighTwistDevissage/AffineFromNegativeTwists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.HighTwistDevissage.isAffine_of_isZero_cohomology_negative_tensorPower`, `Stacks.HighTwistDevissage.isZero_hgroup_directSum_tensorPowModule`, `Stacks.HighTwistDevissage.isZero_hgroup_of_isAmple_of_isZero_negative_tensorPower`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
