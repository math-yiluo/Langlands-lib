# Admissible blowups dominating modifications over a completion

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CompletionRationalSingularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring `A`, `cartierBoundaryReduction_puncturedSpectrum` gives a blowup of `Spec A` in a finitely presented ideal sheaf disjoint from the punctured spectrum whose exceptional divisor is exactly the complement of the preimage of the punctured spectrum ([Stacks, Tag 080Y] over this base).

Suppose `A` has dimension two and its completion `Â` along the maximal ideal is a normal domain. For a modification `q : Y → Spec Â` satisfying the hypothesis `h081S` (the strict-transform statement of [Stacks, Tag 081S], which is not proved here), `exists_isAdmissibleBlowup_isPullback_dominating_adicCompletion` gives an admissible blowup `f : X → Spec A`, relative to the punctured spectrum, a cartesian square exhibiting `Y'` as the base change of `f` to `Spec Â`, and a morphism `Y' → Y` over `Spec Â`. The proof applies the boundary reduction to `Â` to get an admissible blowup of `Spec Â` dominating `Y`, and then descends that blowup to `Spec A`. The result is domination, not that `Y` itself descends.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/CompletionRationalSingularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
