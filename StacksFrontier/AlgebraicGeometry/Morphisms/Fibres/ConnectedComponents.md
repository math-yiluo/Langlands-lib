# Geometric connectedness and numbers of connected components of fibres

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.ConnectedComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`geometricallyConnected_fiber_locus_pullback` proves that, for the canonical base change of f along g, the locus of geometrically connected fibres is the inverse image under g of the corresponding locus for f (Tag 055E). The proof compares the two fibres by extension along the residue-field map, which preserves and reflects geometric connectedness.

`numGeometricConnectedComponents` is the extended natural cardinality of the connected components of the fibre after extending its residue field to a separable closure. `enatCard_connectedComponents_fiberBaseChange` proves that any separably closed extension gives the same count: embed the two fields in a common extension and compare connected components there. For any Cartesian square, `numGeometricConnectedComponents_eq_of_isPullback` then gives equality of the new count function with the old count composed with the base map. These are the definition, independence and base-change parts of Tag 055F; no finite-type hypothesis or finiteness conclusion is needed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [055E](https://stacks.math.columbia.edu/tag/055E) | `geometricallyConnected_fiber_locus_pullback` |  |
| [055F](https://stacks.math.columbia.edu/tag/055F) | `numGeometricConnectedComponents` | the function |
| [055F](https://stacks.math.columbia.edu/tag/055F) | `enatCard_connectedComponents_fiberBaseChange` | well-definedness |
| [055F](https://stacks.math.columbia.edu/tag/055F) | `numGeometricConnectedComponents_eq_of_isPullback` | base change |
| [055F](https://stacks.math.columbia.edu/tag/055F) | `geometricFiber` | geometric fibre |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.4 | `numGeometricConnectedComponents` | geom. # of components |
| EGA | IV 15.5.3 | `numGeometricConnectedComponents` |  |
| EGA | IV 4.5.2 | `numGeometricConnectedComponents` | more general |
| EGA | IV 15.5.3 | `enatCard_connectedComponents_fiberBaseChange` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/ConnectedComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
