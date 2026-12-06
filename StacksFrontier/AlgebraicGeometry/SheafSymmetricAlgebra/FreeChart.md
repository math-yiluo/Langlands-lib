# The section ring of a free symmetric algebra is graded polynomial

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.FreeChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a free module sheaf of rank n+1, the graded section ring of its symmetric algebra over an open U is canonically the polynomial ring in n+1 variables over Γ(U,O_X), with its total-degree grading (`chartSectionsRingEquiv`, with the index `coordIndex n`, a lift of `Fin (n + 1)`). The comparison starts with the standard basis on sections of the free module (`chartBasis`) and the symmetric-power identification with homogeneous polynomials, giving degreewise additive equivalences (`chartPieceEquiv`). These assemble into a ring equivalence of the direct sums (`chartPieceRingEquiv`) using only the multiplication comparison for the free powers.

The two maps preserve grading and are inverse as graded ring maps (`chartGradedHom`, `chartGradedInv`, `chartGradedHom_comp_inv`, `chartGradedInv_comp_hom`). Constants go to the structure map in degree zero (`chartSectionsRingEquiv_C`), while the degree-one coordinates come from the standard basis. Restriction takes basis monomials to the corresponding basis monomials (`resPiece_chartPieceEquiv`) and sends coordinate variables to the corresponding variables in the smaller section ring (`resRingHom_chartSectionsRingEquiv_X`). These identities make the graded comparison suitable for the projective-space chart maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/FreeChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
