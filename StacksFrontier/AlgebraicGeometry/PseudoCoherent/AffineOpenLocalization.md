# Nested restriction on affine opens and transport of pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffineOpenLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_fin_basicOpen_le_cover` covers an affine open of an affine scheme by finitely many ambient basic opens contained in it. The proof refines the cover by the basic-open basis and extracts a finite subcover by quasi-compactness.

For an isomorphism of schemes, pushforward of modules is restriction along the inverse (`pushforwardIsoRestrictInv`, `restrictFunctorCompPushforwardIso`). This and composition of restriction give `restrictFunctorOfLEIso` and `derivedRestrictOfLEObjIso`: for W⊆A, restricting to W agrees with restricting first to A and then to the inverse image of W, after identifying the two open subschemes.

`isPseudoCoherentFromAfterPushforward_isoOfLE` transports pseudo-coherence after derived pushforward along a closed immersion from the single restriction to the double restriction and corresponding closed immersion. It uses invariance under precomposition by the open-scheme isomorphism. The arbitrary-affine-open existence conclusion mentioned in the module comment is not stated in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineOpenLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_affineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
