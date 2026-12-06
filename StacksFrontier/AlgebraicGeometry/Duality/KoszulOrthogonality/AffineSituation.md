# Koszul orthogonality implies the open-restriction unit is invertible

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.AffineSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X = Spec A, U = D(f₁) ∪ … ∪ D(f_r) for a finite sequence in A, j : U ⟶ X the open immersion, and K = `koszulObject f` the sheafified Koszul object. `Stacks.Koszul.Truncation.rightOrthogonal_koszulObject_iff` identifies right orthogonality to the shift closure of K with vanishing of all maps K⟦n⟧ ⟶ E, at any model `HasDerivedCategory.{w}` of D(𝒪_X).

At the locally small model of D(𝒪_X), a local instance of the file, `Stacks.Koszul.Truncation.isIso_unit_of_hom_koszulObject_eq_zero` proves that for E with quasi-coherent cohomology and this orthogonality the unit E ⟶ Rj_*j^*E of the derived restriction–pushforward adjunction is invertible. Its cone restricts to zero because the derived counit on U is invertible. The cone has quasi-coherent cohomology by preservation under restriction and quasi-compact open direct image and by the triangle. It remains right orthogonal because both other vertices are: the direct image is orthogonal by adjunction and j^*K = 0. Affine Koszul detection makes the cone zero. The theorem states the implication from orthogonality to invertibility; the module docstring also lists the converse and the equivalence, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09IR](https://stacks.math.columbia.edu/tag/09IR) | `isIso_unit_of_hom_koszulObject_eq_zero` | (2) implies (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/AffineSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Koszul.Truncation.hom_koszulObject_eq_zero_of_isIso_unit`, `Stacks.Koszul.Truncation.isIso_unit_iff_hom_koszulObject_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
