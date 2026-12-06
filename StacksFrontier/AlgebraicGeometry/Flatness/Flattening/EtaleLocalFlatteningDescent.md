# Descending étale-local flattening to one admissible blowup

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.EtaleLocalFlatteningDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf` (Tag 0814): let S be quasi-compact and quasi-separated, f : X → S any morphism, F a quasi-coherent module on X and U ⊆ S a quasi-compact open. Suppose given finitely many commutative squares j_i ≫ f = f_i ≫ e_i with e_i : S_i → S étale and quasi-compact, j_i : X_i → X étale and jointly surjective, and on each S_i an ideal sheaf I_i with finitely presented closed subscheme and support disjoint from e_i⁻¹(U), such that the strict transform of j_i^* F along the blowup of S_i in I_i is flat over that blowup. Then there is an ideal sheaf I on S, finitely presented and with support disjoint from U, so that the blowup of S in I is U-admissible, along which the strict transform of F is flat over the blowup. The e_i are not required to cover S; joint surjectivity is needed on the X_i.

The proof takes I from `Stacks.EtaleCentre.exists_global_center_locallyDvd`, so that each I_i locally divides the inverse image of I. Flatness is checked at a point x of X ×_S Bl_I(S): pick i and y ∈ X_i over the image of x in X and a neighbourhood W of f_i(y) on which the inverse image of I is I_i · K. Over W the given flatness restricts, survives multiplying the centre by K, and transfers to x along the étale maps W → S_i → S and X_i|_W → X, by imported results on strict transforms.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0814](https://stacks.math.columbia.edu/tag/0814) | `exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf` | the surjectivity half of condition (1) is not assumed; it is unused |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/EtaleLocalFlatteningDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
