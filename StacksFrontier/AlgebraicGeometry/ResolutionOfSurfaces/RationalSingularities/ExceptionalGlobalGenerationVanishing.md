# First cohomology of twists of globally generated modules on the exceptional curve

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalGlobalGenerationVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the exceptional curve `E` of the blowup of `Spec A` in the maximal ideal, in a rational singularity situation, `isZero_firstCohomology_curveTwist_of_generatingSections` gives `H¹(E, ℒ(n)) = 0` for every `n ≥ 0` and every `𝒪_E`-module `ℒ` with a family of global generating sections; no quasi-coherence of `ℒ` is assumed and the family need not be finite. Tensor the presentation `0 → 𝒦 → ⨁ 𝒪_E → ℒ → 0` by the invertible `𝒪_E(n)`. The resulting sequence is exact; the middle term has zero first cohomology by the vanishing of `H¹(E, 𝒪_E(n))` (clause (4) of [Stacks, Tag 0B63], from another file) and the free-module lemma below, and the kernel term has zero second cohomology because `E` is a Noetherian space of dimension at most one.

`isZero_rightDerived_tensorRightModules_free`: on a quasi-compact quasi-separated scheme, for an invertible `ℳ`, if `Hᵖ(X, 𝒪_X ⊗ ℳ) = 0` then `Hᵖ(X, (⨁_I 𝒪_X) ⊗ ℳ) = 0` for every index type `I`, since tensoring by `ℳ` is an equivalence and cohomology commutes with coproducts. `curveTwistUnitIso` identifies `𝒪_E ⊗ 𝒪_E(n)` with `𝒪_E(n)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalGlobalGenerationVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
