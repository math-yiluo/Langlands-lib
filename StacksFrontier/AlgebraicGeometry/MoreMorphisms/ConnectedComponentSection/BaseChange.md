# The component selected by a section commutes with base change

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian base change of the data of a morphism with section, compatible sections select compatible connected components of the fibres. `AlgebraicGeometry.ConnectedAlongSection.locus_eq_preimage_of_isPullback` (Tag 055M) identifies the locus in the new total space with the inverse image of the original locus. On each fibre the comparison is base change along an extension of residue fields. The proof identifies the new selected component with the full inverse image of the original one by geometric connectedness of the component containing the rational section point, and checks that the fibre comparison carries the section point to the original one.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [055M](https://stacks.math.columbia.edu/tag/055M) | `locus_eq_preimage_of_isPullback` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.14 | `geometricallyConnected_flat_connectedComponent` | special case |
| EGA | IV 4.5.15 | `geometricallyConnected_flat_connectedComponent` | special case |
| EGA | IV 4.5.21 | `geometricallyConnected_flat_connectedComponent` | partial |
| SGA | 3 VIB 3.3 | `geometricallyConnected_flat_connectedComponent` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
