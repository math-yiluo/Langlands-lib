# Strict transform as the blowup in the inverse-image centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S` and an ideal sheaf `I` on `S`, `strictTransformBlowUpIso` identifies the strict transform of `X` under the blowup of `S` in `I` with the blowup of `X` in the inverse-image ideal, over `X` (Tag 080E). In particular `strictTransformBlowUpι` realizes this latter blowup as a closed subscheme of the fibre product of `X` with the base blowup.

The comparison is governed by the universal property of blowing up. The strict transform is an object over `X` on which the inverse-image centre is effective Cartier (`isCartierOver_strictTransform`): it is the scheme-theoretic image of the complement of the exceptional preimage, whose inclusion is affine, and `isEffectiveCartierDivisor_comap_imageι_comp` keeps the exceptional divisor effective Cartier on such an image. In the other direction, the blowup of `X` in that centre maps into the fibre product by its classifying map to the blowup of `S` (`blowUpComapToBaseChange`). The ideal defining the strict transform lies in the kernel of this map (`ideal_strictTransform_le_ker_blowUpComapToBaseChange`), since the complement of the exceptional divisor in the blowup of `X` is schematically dense. The resulting maps are inverse by the closed immersion and the universal property. `blowUpLift` and its companion lemmas provide the lift and uniqueness.

For a module `F` on `X`, with no quasi-coherence assumption, `strictTransformSheafBlowUpIso` identifies its strict transform for the base blowup with the pushforward along the closed immersion of the strict transform for the blowup of `X`. The exceptional complements correspond under the immersion; the comparison uses the common restriction there and the universal property of quotienting by supported sections. `exists_strictTransformSheafBlowUpIso` also gives the compatibility with the quotient projections: the comparison on the pullback of `F` is the adjunction unit followed by pushforward of the pullback identification and the quotient map.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080E](https://stacks.math.columbia.edu/tag/080E) | `strictTransformBlowUpIso` | scheme |
| [080E](https://stacks.math.columbia.edu/tag/080E) | `strictTransformSheafBlowUpIso` | sheaf |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 VII 9.5 | `strictTransformBlowUpIso` | First clause only |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/InverseImageCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
