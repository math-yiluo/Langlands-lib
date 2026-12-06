# Composition of strict transforms of sheaves under blowups

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.CompositionBlowUp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let b : Bl_I S → S be the blowup of S in an ideal sheaf I, c the blowup of Bl_I S in an ideal sheaf J, and K an ideal sheaf on S with Supp K = Supp I ∪ b(Supp J), together with an isomorphism `e` over S from the composite c ≫ b to the blowup of S in K. For any f : X → S and any module F on X (no quasi-coherence is assumed), `Stacks.StrictTransform.strictTransformSheaf_comp_blowUp` (Tag 080I part (1)) gives an isomorphism g from the iterated base change to X ×_S Bl_K S, compatible with both projections, and an isomorphism from the pullback along g of the strict transform of F in K to the iterated strict transform, intertwining the two quotient maps out of the pulled-back F. It is `exists_baseChange_iso_sheaf_iso_comp_blowUp` with its vanishing hypothesis discharged.

`supportedSections_sheaf_blowUp_union_eq_zero` supplies that hypothesis: for ideal sheaves J and D on S, if F has no nonzero local sections supported on f⁻¹(Supp D), then its strict transform along the blowup in J has no nonzero local sections supported over Supp J ∪ Supp D. Away from the exceptional preimage the quotient map is an isomorphism and the projection to X is an open immersion (Tag 02OS part (1)), so the hypothesis on F applies there; this reduces the union to the exceptional preimage, where the defining property of the strict transform gives the vanishing. The main theorem applies it with D the exceptional ideal of I and the first strict transform as the module.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080I](https://stacks.math.columbia.edu/tag/080I) | `strictTransformSheaf_comp_blowUp` | part (1): strict transform of a module |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/CompositionBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
