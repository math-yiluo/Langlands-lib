# Countable coproducts in sheaf cohomology

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.CohomologyCoproductDirectSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring R and a family Nᵢ of R-modules indexed in `Type` with decidable equality, `directSumCofanIsColimit` exhibits the direct sum with its summand injections as the coproduct. Its universal map is the linear extension of the component maps, and uniqueness follows by induction over direct-sum elements.

If X is quasi-compact and quasi-separated, `preservesColimitsOfShape_discrete_nat` shows that H^p(X, -) preserves ℕ-indexed coproducts of arbitrary 𝒪_X-modules. It transfers discrete-colimit preservation along the equivalence between the lifted and original index types. Comparing colimit cocones gives the Γ(X, 𝒪_X)-linear isomorphism `cohomologyCoprodDirectSumIso`, H^p(X, ∐ₙ Fₙ) ≅ ⨁ₙ H^p(X, Fₙ). By `map_sigmaι_comp_cohomologyCoprodDirectSumIso_hom`, the cohomology map induced by the n-th coproduct injection, followed by this isomorphism, is the n-th direct-sum injection.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyCoproductDirectSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
