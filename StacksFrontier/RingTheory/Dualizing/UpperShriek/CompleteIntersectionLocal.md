# Localization for the complete intersection duality calculation

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.CompleteIntersectionLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Koszul regular ideal in a Noetherian ring, `Dualizing.LocalCompleteIntersection.exists_away_regular_generators_of_isKoszulRegular` takes regular generators from the localization at a prime `𝔭` containing the ideal and spreads them to some principal open about that prime: there are `g ∉ 𝔭` and a regular sequence in `R_g` generating the extension of the ideal.

For a surjection `R → A` with Noetherian source, `Dualizing.LocalCompleteIntersection.nonempty_homologyIso_away` compares the cohomology in each degree of the localization of `RHom_R(A,R)` with that of `RHom_{R_g}(A_g,R_g)`, where `A_g` inverts the image of `g`. The proof reduces the comparison to localization of Ext (Tags 0A71 and 0A6A); the comparison is `A_g`-linear because `R_g → A_g` is surjective. If the latter derived Hom is isomorphic to `A_g` in a single specified degree, `Dualizing.LocalCompleteIntersection.nonempty_iso_single_away` transports that single-degree description to the former object. The cohomology comparison alone does not assert a general derived base change isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/CompleteIntersectionLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
