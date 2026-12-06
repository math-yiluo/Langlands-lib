# Global flattening from neighborhoods or a base-open cover

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FlatteningNeighborhoodDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Three statements reduce the étale-local flattening of Tag 0814, which needs a finite family of étale squares, to local data. Throughout, S is quasi-compact and quasi-separated, f : X → S has X quasi-compact, F is a quasi-coherent module on X and U ⊆ S is a quasi-compact open; the common conclusion is an ideal sheaf I on S, finitely presented with support disjoint from U, so that the blowup of S in I is U-admissible, along which the strict transform of F is flat over the blowup.

- `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_etaleCover` has the hypotheses of Tag 0814 (squares j_i ≫ f = f_i ≫ e_i with e_i étale and quasi-compact, j_i étale and jointly surjective, centres I_i on S_i, finitely presented and disjoint from e_i⁻¹(U), flattening the strict transform of j_i^* F) for an arbitrary index type. Étale maps are open, so finitely many j_i already cover the quasi-compact X, and `exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf` applies to that finite subfamily.
- `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_baseOpens`: it suffices that every point of S has a quasi-compact open neighbourhood W with such a centre on W flattening the strict transform of F restricted to f⁻¹(W); the squares are the restrictions of f over the W.
- `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_flatteningNeighborhoods`: it suffices that every point of X has a `FlatteningNeighborhood` of f, F and U; the family of squares is indexed by the points of X.

These statements turn local data into a global centre; they do not produce the local data.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FlatteningNeighborhoodDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
