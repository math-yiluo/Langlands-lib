# Testing geometric connectedness over a separable closure

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparableClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme over a field is geometrically connected exactly when its base change to a separable closure is connected (`geometricallyConnected_iff_connectedSpace_baseChange`, Tag 0387). For the converse, every finite separable test field embeds into the chosen separable closure over the base. The iterated base-change comparison gives a surjective projection onto the corresponding finite-level scheme, so connectedness descends to it (the private lemma `descend_connectedSpace`). The finite separable test then gives geometric connectedness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0387](https://stacks.math.columbia.edu/tag/0387) | `geometricallyConnected_iff_connectedSpace_baseChange` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.4 | `descend_connectedSpace` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedSeparableClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
