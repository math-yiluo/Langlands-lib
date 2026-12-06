# Pullback of modules along an open immersion of ringed spaces preserves injectives

Module `StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.OpenImmersionPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : U → X be an open immersion of ringed spaces (one universe throughout). `openImmersionImageIso i` is an isomorphism of ringed spaces from U onto the open subspace of X cut out by the image `immImage i`, and `openImmersionImageIso_hom_comp` shows that i is this isomorphism followed by the inclusion `openSubspaceInclusion` of that subspace.

For an open subset U of X, the concrete restriction `moduleRestriction X U` of 𝒪_X-modules is left adjoint to pushforward along the inclusion of the open subspace (`moduleRestrictionAdjunction`, from the adjunction between image and preimage of opens), hence isomorphic to the pullback along it (`modulePullbackOpenInclusionIso`, uniqueness of left adjoints). Restriction preserves injective objects, so pullback along the inclusion does (`modulePullbackOpenInclusion_preservesInjective`). With the factorization `modulePullbackOpenImmersionIso` of i^* and the fact that pullback along an isomorphism is an equivalence, `modulePullback_preservesInjectiveObjects` shows that i^* preserves injective objects.

The other declarations are comparisons used for the relative Mayer–Vietoris sequence:

- `modulePullbackPushforwardIso_of_iso`: e^* ⋙ e_* ≅ 𝟭 for an isomorphism e of ringed spaces.
- `restrictedPushforwardIso`: restricting to an open U, pushing forward along the inclusion j of U and then along f is isomorphic to j^* ⋙ (j ≫ f)_*.
- `restrictedPushforwardOpenImmersionIso`: for the inclusion j of the image of i, j^* ⋙ (j ≫ f)_* ≅ i^* ⋙ (i ≫ f)_*.
- `openImmersionImages_cover_intersection`: if the ranges of open immersions iU and iV cover X and the range of an open immersion iW is their intersection, then `immImage iU ⊔ immImage iV = ⊤` and `immImage iW = immImage iU ⊓ immImage iV`.

The title of the module docstring also calls the pullback exact; the file does not prove exactness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/OpenImmersionPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RelativeMayerVietoris.modulePushforwardIso_isEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
