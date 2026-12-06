# Restriction of locally presented modules along site functors

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous `G : D ⥤ C` between sites with the same object and morphism universes, and an isomorphism of ring sheaves `φ` from `S` to the restriction of `R`, `hasGlobalPresentation_pushforward` transports global module presentations when the induced module functor preserves colimits in the presentation universe. `pushforwardUliftForPresentationIso` compares transport before and after lifting section universes, and the ring isomorphism identifies the free rank-one units.

`isQuasicoherentOnSite_pushforward` assumes cocontinuity as well, continuity on slices, and colimit preservation for the relevant functors along the slices (including composition along an arrow from the image object). Cocontinuity refines the cover by objects carrying presentations, and colimit preservation transports each presenting coproduct and cokernel. `isQuasicoherentOnSite_restriction` specializes to `φ = 𝟙` for the restricted ring sheaf and proves the needed colimit preservation by `pushforward_preservesColimits`, sheafification of abelian presheaves on the slice sites being available in the presentation universe.

`overPost_isDenseSubsite` shows that a dense subsite functor induces one on slices. The proof checks covering sieve detection, cover density, and local fullness and faithfulness, refining the local lifts to commute with the structure arrows. The quasi-coherence results here go in the restriction direction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentDenseSubsite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
