# A dense separated open of a quasi-compact scheme

Module `StacksFrontier.AlgebraicGeometry.Properties.AmpleAndExtension.SuitableAffineOpens`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_dense_open_isSeparated` gives a dense open subscheme separated over the terminal scheme in every quasi-compact scheme `X`. Take a finite affine open cover and proceed by induction over the union of its opens. If `V'` is a separated open dense in the union treated so far, add the part of the next affine open outside the closure of `V'`. This part is separated as an open subscheme of an affine scheme, and its union with `V'` is separated because the two opens are disjoint and the union is their coproduct. The new union is dense in the enlarged union: points of the affine open not added were already in the closure of `V'`. No Noetherian, reduced, or irreducibility assumption is imposed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03J1](https://stacks.math.columbia.edu/tag/03J1) | `exists_dense_open_isSeparated` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 5.8.3 | `exists_dense_open_isSeparated` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/SuitableAffineOpens.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
