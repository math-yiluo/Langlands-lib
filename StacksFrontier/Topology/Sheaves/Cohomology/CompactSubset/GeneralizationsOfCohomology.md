# Cohomology along a quasi-compact subset stable under generalization

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.GeneralizationsOfCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a spectral space and K ⊆ X quasi-compact and stable under generalization (`SpectralSubset.IsStableCompact K`). For an abelian sheaf F on X the file proves that the comparison map `cohomologyOfClosedMap K F p` of Tag 09V3,

colim_{U ⊇ K open} Hᵖ(U, F) → Hᵖ(K, F|_K),

is an isomorphism for every p ∈ ℕ. In the cohomological part X is in `TopCat.{u}`, sheaves take values in `AddCommGrpCat.{u}`, and `HasExt.{u}` is assumed for abelian sheaves on X and on K.

## Main results

- `StableCompact.eq_iInter`, `mem_iff`, `directed`, `exists_subset`, `exists_inter_subset`: K is the intersection of its quasi-compact open neighbourhoods, which are codirected; an open containing K contains one of them, and an open containing K ∩ N₁ ∩ N₂ (N₁, N₂ quasi-compact open) contains U ∩ N₁ ∩ N₂ for one of them.
- `isStableCompact_image_of_isCompact`: a quasi-compact open of K has quasi-compact, generalization-stable image in X (no spectral hypothesis).
- `exists_ambientSection_eq_of_isStableCompact`: for any S ⊆ X and an open V of S whose image in X is quasi-compact and stable under generalization, every section of F|_S over V is induced by a section of F on an open of X containing that image. Here F takes values in a concrete category with limits and colimits whose forgetful functor preserves limits and filtered colimits and reflects isomorphisms, with morphisms in the universe of X.
- `surjective_subsetSectionsMap_of_isStableCompact`: the degree-zero comparison `subsetSectionsMap F K` is surjective.
- `surjective_restriction_pullback_of_isFlasque`: for a flasque abelian sheaf I and opens V ⊆ V₀ of K with V quasi-compact, (I|_K)(V₀) → (I|_K)(V) is surjective.
- `isZero_cohomologyPresheaf_pullback_of_isFlasque_of_isStableCompact` and its injective case `isZero_cohomologyPresheaf_pullback_of_injective_of_isStableCompact`: Hᵖ(K, I|_K) = 0 for p > 0. `ext_eq_zero_of_injective_restriction_of_isStableCompact` states it on elements of Extᵖ(ℤ_K, I|_K).
- `isIso_cohomologyOfClosedMap_zero_of_isStableCompact`, `surjective_cohomologyOfClosedMap_succ_of_isStableCompact`, `bijective_cohomologyOfClosedMap_of_isStableCompact`, `isIso_cohomologyOfClosedMap_of_isStableCompact`: degree 0, the surjectivity step, and the result.

## Proofs

Lifting a section: locally it comes from sections of F on quasi-compact opens N; finitely many cover the image; two of them agree near the image inside N_p ∩ N_q, because their germs agree there; one quasi-compact open neighbourhood M is small enough for all pairs, and the restrictions to M ∩ N_p glue. Vanishing: K is spectral, and the Čech criterion applies because Čech cohomology of finite covers by quasi-compact opens vanishes, restrictions onto quasi-compact opens being surjective; flasqueness extends a section from an open of X to X. Bijectivity is by induction on p, embedding F into an injective sheaf: injectivity in degree p + 1 is `injective_cohomologyOfClosedMap_succ`, and surjectivity lifts a class through the connecting map, using the vanishing for the injective middle term.

## Watch for

The module docstring also announces the case of the generalizations of a quasi-compact E, with a colimit over its quasi-compact open neighbourhoods; the file lacks it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/GeneralizationsOfCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 16 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Topology.cohomologyOfGeneralizationsMap`, `Stacks.Topology.compactNeighborhoodCohomology`, `Stacks.Topology.compactOpenNhdsFunctor`, `Stacks.Topology.compactOpenNhdsFunctor_faithful`, `Stacks.Topology.compactOpenNhdsFunctor_full`, `Stacks.Topology.initial_compactOpenNhdsFunctor`, `Stacks.Topology.isIso_cohomologyOfGeneralizationsMap`, `Stacks.Topology.isStableCompact_generalizationsOf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
