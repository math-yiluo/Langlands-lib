# Direct images along affine morphisms and local presentations

Module `StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

In `Stacks.AlgebraicGeometry.AffinePushforward`, `restrictPushforwardIso` identifies the restriction of f_*M to an open V in the target with the direct image of M restricted to f⁻¹(V) along the induced map to V. The comparison `opensFunctorRestrictIso` equates the two computations of inverse images of opens, and the structure-ring maps agree on sections. No affineness assumption is needed for this isomorphism.

The results `isQuasicoherent_pushforward_of_isIso`, `isQuasicoherent_pushforward_specMap` and `isQuasicoherent_pushforward_of_isAffine` give quasi-coherent direct images along isomorphisms, maps of spectra and maps between affine schemes, respectively. Across an isomorphism the direct image is isomorphic to restriction in the inverse direction. On spectra the comparison from the tilde of global sections is invertible, and the affine case transports along the identifications with spectra.

On a scheme, `presentationOver` transports a presentation on an open subscheme to the corresponding slice via the equivalence of module categories and the comparison of the structure sheaves. `nonempty_presentation_of_isoSpec` obtains a global presentation of a quasi-coherent module on a scheme isomorphic to a spectrum, from a presentation of the tilde of global sections. The theorem `isQuasicoherent_of_presentations` proves quasi-coherence from presentations of the restrictions to the members of an open cover with index type in the scheme universe, through the quasi-coherent data `quasicoherentDataOfPresentations`.

Finally, the instance `pushforward_isQuasicoherent_of_isAffineHom` gives the direct image result for an affine morphism f. Each affine open V of the target has affine inverse image, so by `restrictPushforwardIso` the restriction of f_*F to V is the direct image along the induced map between two affine schemes, hence quasi-coherent; `nonempty_presentation_of_isoSpec` gives it a presentation, and `isQuasicoherent_of_presentations` applies to the cover by affine opens.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KG](https://stacks.math.columbia.edu/tag/02KG) | `pushforward_isQuasicoherent_of_isAffineHom` | quasi-coherence of the direct image |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffinePushforward/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
