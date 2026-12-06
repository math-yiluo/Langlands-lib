# Coherent modules under a closed immersion

Module `StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion `i : Z ⟶ X` of locally Noetherian schemes, `pushforwardCoh` takes coherent modules on `Z` to coherent modules on `X` killed by the ideal of `Z`. Here `AnnihilatedByKer` means that each section of the kernel of the comorphism kills all module sections over the same open. For a quasi-compact morphism, `annihilatedByKer_iff_ker_ideal` identifies this with annihilation by the kernel ideal on affine opens. The test may be run locally (`annihilatedByKer_of_forall_exists_affineOpen`, also for quasi-compact `i`): it suffices that every point of every open `U` have an affine neighbourhood `V ⊆ U` over which the kernel ideal annihilates the sections, since annihilation of a section is a local condition.


The functor `pushforwardCoh` is essentially surjective onto this subcategory (`pushforwardCoh_essSurj`), since a coherent module is quasi-coherent, the essential-image criterion for quasi-coherent modules realizes it as a direct image, and coherence of the direct image reflects to the source.

When only the target is assumed locally Noetherian, `isLocallyNoetherian_of_isClosedImmersion` proves the same of the source using the quotients of Noetherian rings on affine opens. Thus `isCoherent_pushforward_of_isClosedImmersion` gives coherence of pushforward under that weaker assumption. Conversely, `exists_isCoherent_pushforward_iso_of_smul_eq_zero` realizes a coherent module annihilated by the ideal as the pushforward of its pullback, which is coherent; the adjunction unit is invertible by the annihilation criterion. These are the indicated parts of Tag 087T. The module docstring announces that `pushforwardCoh` is an equivalence; its full faithfulness is not stated in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [087T](https://stacks.math.columbia.edu/tag/087T) | `pushforwardCoh` | the induced functor |
| [087T](https://stacks.math.columbia.edu/tag/087T) | `isCoherent_pushforward_of_isClosedImmersion` | coherence of the direct image |
| [087T](https://stacks.math.columbia.edu/tag/087T) | `exists_isCoherent_pushforward_iso_of_smul_eq_zero` | essential surjectivity onto coherent modules |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedPushforward/Coherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 9 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isCoherent_pushforward_iso_iff_smul_eq_zero`, `Stacks.ClosedImmersion.fullyFaithfulPushforwardCoh`, `Stacks.ClosedImmersion.pushforwardCohEquivalence`, `Stacks.ClosedImmersion.pushforwardCoh_comp_ι`, `Stacks.ClosedImmersion.pushforwardCoh_faithful`, `Stacks.ClosedImmersion.pushforwardCoh_full`, `Stacks.ClosedImmersion.pushforwardCoh_isEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
