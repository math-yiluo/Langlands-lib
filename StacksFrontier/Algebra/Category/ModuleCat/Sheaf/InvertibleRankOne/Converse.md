# Invertible modules are locally free of rank one

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Converse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space with local stalk rings, `Invertible.isLocallyTrivial_of_isInvertible` gives a local trivialization of a tensor-invertible module L, and `Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible` gives finite local freeness of rank one. Over a local ring A, a linear isomorphism Θ : M ⊗ P ≃ A takes the value 1 on a pure tensor: Θ⁻¹(1) is a finite sum of pure tensors, the value of at least one of them is a unit, and rescaling gives a pure tensor mapping to 1 (`exists_tmul_eq_one_of_isLocalRing`). If M is invertible and Θ(m₀ ⊗ n₀) = 1, then a ↦ a • m₀ is a bijection A → M (`bijective_smul_of_tmul_eq_one`, over any commutative ring): contraction against n₀ is a left inverse, hence a two-sided one.

For sheaves, invertibility gives N with ψ : L ⊗ N ≅ 𝒪_X. Near a point the two factors are germs of sections s and b whose pairing becomes 1 after shrinking (`exists_tensorPairing_eq_one_nhds`). Then multiplication by the germ of s is bijective at every point of that neighbourhood U (`bijective_smul_grpGerm_of_tensorPairing_eq_one`), so c ↦ c • s is injective on sections over every V ≤ U and locally surjective, and `nonempty_over_iso_unit_of_tensorPairing_eq_one` gives L|_U ≅ 𝒪_X|_U. Space, rings and modules share one universe (`RingedSpace.{u, u}`). The module docstring also announces the same conclusion for the `AlgebraicGeometry` spelling of invertibility; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/Converse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible_algebraicGeometry`, `Stacks.SheafOfModules.grpGerm_eq_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
