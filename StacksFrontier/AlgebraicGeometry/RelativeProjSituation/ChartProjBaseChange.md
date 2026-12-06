# Base change on affine charts of relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.ChartProjBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : S′ → S` be a morphism between bases of relative Proj situations, with a unital graded map `Φ : g^*𝒜 → 𝒜′` that is an isomorphism in every nonnegative degree. For affine opens `W ⊆ S` and `W′ ⊆ g⁻¹W`, `isPullback_toSpecZero_gradedBaseChange` identifies `Proj 𝒜′(W′)` with the pullback of `Proj 𝒜(W)` along the induced morphism between the spectra of the degree-zero rings. The proof uses the base-change condition on homogeneous localization charts and the containment of irrelevant ideals that defines the Proj map.

`isPullback_projInclusionToOpen_gradedBaseChange` gives the corresponding Cartesian square over `W′ → W`. It pastes the square over the degree-zero spectra with the degree-zero base-change square and the square of affine identifications. For the last square, `isoSpec_inv_resLE` identifies the restriction of g with the spectrum of its map on sections `appLE`, by comparing both maps after the open immersion into S. The conclusion here is for a compatible pair of affine opens, not yet for the globally glued schemes.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.1.1 | `isPullback_projInclusionToOpen_gradedBaseChange` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartProjBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
