# Sections of tensor powers on open subschemes

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullbackLocalMulRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module M on a scheme Y, an open U, and `n ≥ 0`, `restrictNatTensorPowIso` compares `(M^(⊗n))|_U` with `(M|_U)^(⊗n)` through integer powers and their pullback isomorphism. For `x ∈ Γ(U, M^(⊗n))`, `restrictPowSection_eq` identifies the associated global section of `(M|_U)^(⊗n)` with the ordinary section on the open subscheme transported by this comparison. The proof uses naturality of the pullback unit and of restriction.

`nonvanishingOpen_restrictPowSection` identifies its nonvanishing open with the inverse image of the original nonvanishing open under the inclusion `U ↪ Y`. The fibrewise nonzero condition is invariant under the comparison isomorphism. `restrictSection_add` applies to any module; `restrictPowSection_add` and `restrictPowSectionHom` give additivity and the resulting additive homomorphism for the tensor powers.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullbackLocalMulRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
