# Geometric connectedness under field extension

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any field extension K/k, a scheme over k is geometrically connected if and only if its base change to K is geometrically connected over K (`geometricallyConnected_iff_baseChange_fieldExtension`, Tag 054N). One direction uses stability under base change. For the converse, given a field extension of k to test, choose a common field receiving that field and K over k. The iterated base-change comparison gives connectedness after extending to this common field, and the surjective scalar-extension projection descends connectedness to the test field.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054N](https://stacks.math.columbia.edu/tag/054N) | `geometricallyConnected_iff_baseChange_fieldExtension` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
