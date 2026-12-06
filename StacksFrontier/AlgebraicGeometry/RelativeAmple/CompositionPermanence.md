# Relative ampleness descends from a composite to its first map

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.CompositionPermanence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Y and g : Y → S, `isRelativelyAmple_of_comp` shows that an invertible module L ample relative to g∘f is ample relative to f, provided f is quasi-compact (Tag 0C4L).

At each point of Y choose an affine neighbourhood mapping into an affine open of S. Its inverse image in X under f is quasi-compact and is open in the inverse image of the chosen affine open of S. The restriction of an ample module to this quasi-compact open is ample. Locality on the base now gives the conclusion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C4L](https://stacks.math.columbia.edu/tag/0C4L) | `isRelativelyAmple_of_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/CompositionPermanence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
