# The fibrewise connected component selected by a section

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Section`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ConnectedAlongSection` packages a scheme morphism f : X → Y with a section s. At y, `sectionPoint` is the point of the fibre given by s(y), and `fiberComponent` is its connected component. The set `locus` is the union in X of the images of these components (Tag 055L).

`mem_locus` expresses membership by an explicit point of a selected component. `fiberι_preimage_locus` identifies the trace on each fibre with its selected component: if two fibre points have the same image in X, their base points agree and their fibre points agree by injectivity of the fibre inclusion. No openness of the locus is asserted.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [055L](https://stacks.math.columbia.edu/tag/055L) | `ConnectedAlongSection` | the sectioned morphism |
| [055L](https://stacks.math.columbia.edu/tag/055L) | `fiberComponent` | the component X⁰_y |
| [055L](https://stacks.math.columbia.edu/tag/055L) | `locus` | the union X⁰ |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 15.6.5 | `fiberComponent` |  |
| EGA | IV 15.6.8 | `fiberComponent` |  |
| EGA | IV 15.6.4 | `locus` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Section.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
