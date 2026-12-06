# Finite Tor dimension of derived direct image between affine schemes

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.AffineSchemeTorDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a perfect morphism h between affine schemes and an object B with quasi-coherent cohomology and finite Tor dimension on its source, `hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine` proves finite Tor dimension of Rh_*B. This is the affine scheme case of the Tor-dimension part of Tag 08EV.

The proof uses the Cartesian square given by the isomorphisms of the two affine schemes with spectra of their global-section rings (`isPullback_isoSpec`, with the ring map `h.appLE ⊤ ⊤`). `perfectTorAmplitude_appLE_top` extracts from perfectness of h finite Tor dimension of the source ring over the target ring; `exists_tildeComplex_iso` (Tag 06Z0, read at a complex) gives, for an object on `Spec R` with quasi-coherent cohomology, an isomorphism with the sheafification of some complex of R-modules. The affine ring-map computation then applies, and derived pushforward is carried along the square by Tag 08FE and Tor amplitude by `hasTorAmplitude_restrictFunctor_iso_iff`, which transports it along an isomorphism of schemes. The module-complex presentation is an existence statement, not an identification of the chosen complex with derived global sections.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 III 6.3 | `hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineSchemeTorDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
