# Geometric connectedness from a map into a connected scheme

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A connected scheme over k is geometrically connected if it receives a morphism over k from a geometrically connected scheme (`geometricallyConnected_of_comp_of_connectedSpace`, Tag 056R). Base change to a separable closure preserves connectedness of the source. If the target became disconnected there, the Galois connectedness criterion would force the original target to be disconnected. Thus the separable-closure test gives geometric connectedness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056R](https://stacks.math.columbia.edu/tag/056R) | `geometricallyConnected_of_comp_of_connectedSpace` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
