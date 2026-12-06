# Detecting a zero module sheaf by stalks

Module `StacksFrontier.AlgebraicGeometry.OneDimensionalLocal.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `𝒪_X`-module `M : X.Modules` on a scheme `X`, `isZero_of_forall_isZero_stalk` proves that `M` is a zero object if every stalk of `M` is zero. The underlying sheaf of abelian groups is zero by the stalkwise zero criterion. The map `M ⟶ 0` is then an isomorphism after forgetting to presheaves of abelian groups; reflection of isomorphisms gives the zero-object assertion for `M`. No dimension or locality assumption on `X` is needed. The module docstring describes the vanishing of higher direct images from a retrocompact open (Tag 09N8), its hypotheses and an affineness result for opens of a one-dimensional local spectrum; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/OneDimensionalLocal/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isAffineOpen_of_krullDimLE_one`, `Stacks.AlgebraicGeometry.OneDimensionalLocal.FlatBaseChangeVanishing`, `Stacks.AlgebraicGeometry.OneDimensionalLocal.HigherDirectImageVanishingAffine`, `Stacks.AlgebraicGeometry.OneDimensionalLocal.PullbackFromSpecStalkDetectsStalk`, `Stacks.AlgebraicGeometry.OneDimensionalLocal.higherDirectImageVanishingAffine_of_rightDerivedPlus`, `Stacks.AlgebraicGeometry.OneDimensionalLocal.isZero_rightDerived_pushforward_of_isRetrocompact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
