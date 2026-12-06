# Global functions on a scheme finite over a field

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k and a finite morphism `g : Y → Spec k`, `AlgebraicGeometry.finite_globalSections_of_isFinite_over_field` gives finiteness of `Γ(Y, 𝒪_Y)` as a k-module for the algebra structure induced by g. The map on global functions is finite because g is finite and the target is affine; composing with `k ≅ Γ(Spec k, 𝒪)` gives the result. The module docstring also announces that Y is finite, that its stalks are finite over k, and the dimension formulas `dim_k Γ(Y, 𝒪_Y) = ∑_y dim_k 𝒪_{Y,y}` and `dim_k 𝒪_{Y,y} = length(𝒪_{Y,y}) · [κ(y) : k]`; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteOverFieldStalks.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finite_of_isFinite_over_field`, `AlgebraicGeometry.finite_stalk_of_isFinite_over_field`, `AlgebraicGeometry.finrank_globalSections_eq_finsum_finrank_stalk`, `AlgebraicGeometry.finrank_globalSections_eq_sum_finrank_stalk`, `AlgebraicGeometry.finrank_stalk_eq_length_mul_finrank_residueField`, `AlgebraicGeometry.isArtinianRing_globalSections_of_isFinite_over_field`, `Stacks.RingTheory.finrank_eq_length_mul_finrank_residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
