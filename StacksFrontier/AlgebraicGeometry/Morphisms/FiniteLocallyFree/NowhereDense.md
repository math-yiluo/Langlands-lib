# Images of closed nowhere dense sets under finite morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.NowhereDense`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite morphism f and a closed nowhere dense subset T of its source, `isNowhereDense_image_of_isFinite` proves that f(T) is nowhere dense (Tag 03HX). Closedness of T is a hypothesis. The combined closed-and-nowhere-dense statement that the module docstring lists is not in the file; closedness of the image is Mathlib's `AlgebraicGeometry.Scheme.Hom.isClosedMap`, a finite morphism being universally closed.

The proof works over an affine cover of the target. A surjective finite locally free cover permits a closed embedding of the base-changed source into a scheme covered set-theoretically by finitely many closed sections. The topological argument detects a hypothetical interior by one of the sections and shrinks it so that the section's image over it is a nonempty open set inside the transported copy of T. This contradicts nowhere denseness. Openness and surjectivity of the cover let the result descend.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03HX](https://stacks.math.columbia.edu/tag/03HX) | `isNowhereDense_image_of_isFinite` | nowhere denseness of the image |
| [03HX](https://stacks.math.columbia.edu/tag/03HX) | `AlgebraicGeometry.Scheme.Hom.isClosedMap` | closedness of the image |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/NowhereDense.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Morphisms.isClosedNowhereDense_image_of_isFinite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
