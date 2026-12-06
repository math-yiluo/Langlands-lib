# A residue-field criterion for geometric connectedness

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A connected scheme over k is geometrically connected if it has a point at which k is algebraically closed in the residue field (`geometricallyConnected_of_connectedSpace_of_algebraicClosure_eq_bot`, Tag 04KV). The residue-field scheme of that point is geometrically irreducible, hence geometrically connected, over k by the field criterion. Mapping that scheme to X gives geometric connectedness of X by the criterion for a connected scheme receiving such a map.

In particular, if the structure map admits a section Spec k → X, its domain is geometrically connected over k, and the same criterion gives the rational-point consequence (`geometricallyConnected_of_connectedSpace_of_section`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04KV](https://stacks.math.columbia.edu/tag/04KV) | `geometricallyConnected_of_connectedSpace_of_algebraicClosure_eq_bot` | point with algebraically closed base field |
| [04KV](https://stacks.math.columbia.edu/tag/04KV) | `geometricallyConnected_of_connectedSpace_of_section` | rational-point consequence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIA 2.1.2 | `geometricallyConnected_of_connectedSpace_of_section` | Y = Spec of field ext |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
