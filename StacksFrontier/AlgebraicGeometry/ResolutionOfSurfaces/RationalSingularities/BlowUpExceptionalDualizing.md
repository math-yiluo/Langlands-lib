# The exceptional adjunction module as a negative twist

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpExceptionalDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exceptionalDualizingModule` takes any module ω_X on the maximal-ideal blowup X to H¹ of derived sheaf Hom with exact support in its exceptional divisor E. The effective Cartier divisor formula identifies this module with the tensor of the restriction of ω_X and the normal sheaf of E.

The exceptional ideal is the degree-one twist, so ℐ_E ⊗ 𝒪_X(−1) ≅ 𝒪_X (`exceptionalIdealTensorTwistNegOneIso`); a tensor inverse of an invertible module is its dual (Tag 0B8K), so 𝒪_X(−1) ≅ 𝒪_X(E) (`twistNegOneIsoDivisorSheaf`), and restricting identifies the normal sheaf with 𝒪_E(−1) (`normalSheafIsoCurveTwistSheaf`). Hence `nonempty_exceptionalDualizingModule_iso_curveTwist` gives H¹ of the derived support functor as ω_X restricted to E and twisted by −1. This is the module calculation for clause (1) of Tag 0B64; identifying it with the dualizing sheaf over the residue field under normalization is a separate result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpExceptionalDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
