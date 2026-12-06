# Pseudo-coherence tests on a standard affine open cover

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StandardOpenSideCondition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an affine base S, the section ring of finite-dimensional affine space is the corresponding polynomial algebra (`AffineSpace.algEquivMvPolynomial`). A closed immersion of an affine Y into that space over S presents Γ(Y,𝒪_Y) as a quotient of this polynomial algebra (`exists_algHom_specMap_of_isAffine`). If Γ(Y,𝒪_Y) is a finite-type Γ(S,𝒪_S)-algebra, relatively pseudo-coherent as a module over itself, the pushed-forward structure sheaf is pseudo-coherent for each such presentation (`pushforwardStructureSheafPseudoCoherentOver_of_relative`). This side condition, `PushforwardStructureSheafPseudoCoherentOver`, asks only for closed immersions compatible with the maps to S.

Γ(𝔸ᴹ_S) is of finite type and relatively pseudo-coherent over Γ(S) (`algebraFiniteType_appTop`, `isModuleRelativelyPseudoCoherent_appTop`, through `algEquivMvPolynomialFin`), and so is its localization away from one element; hence the side condition holds at every standard open D(a) of 𝔸ᴹ_S (`pushforwardStructureSheafPseudoCoherentOver_basicOpen`). Under this side condition, `exists_isPseudoCoherentFromAfterPushforward_of_comp_over` composes a test with a further closed immersion into an affine space over S, and `exists_isPseudoCoherentFromAfterPushforward_basicOpen_over` passes a test on X to a basic open of X. Conversely, `exists_isPseudoCoherentFromAfterPushforward_of_forall_basicOpen_over` takes any closed immersion i of X into 𝔸ᴹ_S over S, lifts the gⱼ to sections yⱼ with i⁻¹D(yⱼ) = D(gⱼ), checks the test on each D(yⱼ) (`isPseudoCoherentFromAfterPushforward_morphismRestrict_basicOpen_over`, using Tag 09VC and the converse half of Tag 09VA), and uses that the derived pushforward vanishes off the closed image.

`isPseudoCoherentFrom_some_iff_forall_standardCover` proves Tag 09VE for a quasi-compact locally finite type f : X → S between affine schemes (quasi-compactness is not used), a finite standard-open cover of X by the D(gⱼ), and any derived module sheaf E. The existence, on every member, of a closed immersion into an affine space over S with m-pseudo-coherent pushforward is equivalent to the existence of one such closed immersion of X. The structure-sheaf side condition is proved for this comparison rather than assumed in the final equivalence. The derived categories are those of `HasDerivedCategory.standard`, made a local instance.

The module docstring also announces Tag 09VD and the side condition at an affine space over a standard open of S; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09VE](https://stacks.math.columbia.edu/tag/09VE) | `isPseudoCoherentFrom_some_iff_forall_standardCover` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StandardOpenSideCondition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 15 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_basicOpen_of_affineOpen_over`, `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_of_affineOpen_over`, `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict`, `AlgebraicGeometry.Scheme.Modules.pushforwardStructureSheafPseudoCoherentOver_affineSpace`, `PseudoCoherence.isModuleRelativelyPseudoCoherent_localizationAway_mvPolynomial`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
