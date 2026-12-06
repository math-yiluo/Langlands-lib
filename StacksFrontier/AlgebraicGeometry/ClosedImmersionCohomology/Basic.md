# Cohomology along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`closedImmersionCohomologyIso`: for a closed immersion of schemes `i : Z → X` and every `n`, the `n`-th cohomology of a sheaf of modules `G` on `Z`, with scalars restricted along `i.appTop : Γ(X, ⊤) → Γ(Z, ⊤)`, is naturally isomorphic to the `n`-th cohomology of `i_*G` on `X`. `cohomologyObjIsoPushforward` is the inverse isomorphism at a fixed `G`. Cohomology here is Mathlib's ℕ-indexed right derived functor of module-valued global sections. No quasi-coherence or Noetherian assumption is needed.

By `rightAcyclic_moduleGlobalSections_pushforward_injective`, for an arbitrary morphism of schemes the pushforward of an injective module is acyclic for global sections on the target ([Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)). For a closed immersion the pushforward is also exact, so the derived functor of the composite `Γ_X ∘ i_* = Γ_Z` collapses degree by degree, starting from the imported underived identification `sectionsRestrictionIsoTop`. The proof does not assume that pushforward preserves injectives.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
