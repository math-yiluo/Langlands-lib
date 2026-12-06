# Localizing a pseudo-coherent derived pushforward on the target

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → Y be a closed immersion and let E be a derived module sheaf on Z whose derived pushforward along i is m-pseudo-coherent. For any open W⊆Y, `IsPseudoCoherentFromAfterPushforward.morphismRestrict` proves that the derived pushforward of the restriction of E to i⁻¹(W) along the restricted closed immersion `i ∣_ W` is m-pseudo-coherent on W. Hypothesis and conclusion are stated with `IsPseudoCoherentFromAfterPushforward` (the local condition of Tag 09UI), which says that the derived pushforward is m-pseudo-coherent in the sheaf-level sense.

The proof first restricts the original pushforward to W, preserving pseudo-coherence, then uses the derived restriction–pushforward comparison. It identifies the scheme and ringed-space versions of the restricted morphisms (`restrictHom_eq_morphismRestrict'`) and of the restriction functors on derived categories (`derivedRestrictModulesIsoRestrictFunctor`); the congruence lemma `IsPseudoCoherentFrom.derivedPushforwardOXMod_congr` transports pseudo-coherence across an equality of morphisms. This is the localization step used in the proof of Tag 09VD. The derived categories are those of `HasDerivedCategory.standard`, made a local instance.

The module docstring also announces the second paragraph of the proof of Tag 09VD and Tag 09VD at standard opens, with the side condition they need; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.PushforwardStructureSheafPseudoCoherent`, `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_basicOpen`, `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_basicOpen_of_affineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
