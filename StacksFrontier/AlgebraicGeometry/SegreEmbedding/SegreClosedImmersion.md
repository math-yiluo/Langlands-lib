# The Segre presentation gives a closed immersion of projective spectra

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.SegreClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring map `ψ : 𝒜 →+*ᵍ ℬ` whose domain of definition is all of `Proj ℬ` and which is surjective on components in all sufficiently large degrees, the induced morphism `RelativeProj.mapHomOfTop 𝒜 ℬ ψ hdom : Proj ℬ ⟶ Proj 𝒜` is a closed immersion (`isClosedImmersion_mapHomOfTop`); it is `ProjTwistChain.mapHom` composed with isomorphisms, and that morphism is a closed immersion by `isClosedImmersion_mapHom_of_eventually_surjective`.

The Segre presentation is surjective in every degree, and eventual surjectivity also makes its domain of definition everything, so it induces `segreProjHom R X Y`, a closed immersion from the Proj of the Segre ring into the Proj of the polynomial ring on `X × Y` (`isClosedImmersion_segreProjHom`). With the canonical gradings supplied inside the definitions this is `segreProjMap : projSegre R X Y ⟶ projPoly R (X × Y)` (`isClosedImmersion_segreProjMap`).

Over `ULift ℤ`, composing with `segreTargetIso` gives `absoluteSegreHom n m`, a closed immersion into `projectiveSpaceAtUniverse (n * m + n + m)` with domain the Proj of the Segre ring (`isClosedImmersion_absoluteSegreHom`), proved unconditionally. `absoluteSegre_of_projSegreIso` gives `AbsoluteSegre n m` once an isomorphism of `projSegre` with `projectiveSpaceOver m (projectiveSpaceAtUniverse n)` is supplied; that isomorphism is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
