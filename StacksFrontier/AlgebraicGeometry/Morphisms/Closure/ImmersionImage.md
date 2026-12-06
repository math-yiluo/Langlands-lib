# An immersion as an open of its scheme-theoretic image

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an immersion which is quasi-compact or has reduced source, its factorization to its scheme-theoretic image is an open immersion (`isOpenImmersion_toImage`), and its open image is scheme-theoretically dense there (`isSchemeTheoreticallyDense_toImage`). In the quasi-compact case the map to the image is scheme-theoretically dominant (`isSchemeTheoreticallyDominant_toImage_of_quasiCompact`, for any quasi-compact morphism), and this persists on restriction to target opens. In the reduced-source case the image is reduced and the dense immersion to it gives the open and schematic-density assertions. Both tagged conclusions concern the map to the image, not the original immersion into its ambient scheme. The module docstring also announces a result on topological density of the image; the file does not hold it (a private instance gives dominance onto the image for a reduced source).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01RG](https://stacks.math.columbia.edu/tag/01RG) | `isOpenImmersion_toImage` | open immersion |
| [01RG](https://stacks.math.columbia.edu/tag/01RG) | `isSchemeTheoreticallyDense_toImage` | scheme-theoretic density |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.5.10 | `isOpenImmersion_toImage` | Y open in closure |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Closure/ImmersionImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isDominant_toImage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
