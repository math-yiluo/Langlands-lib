# Testing geometric connectedness on finite separable extensions

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedFiniteSeparable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme over k is geometrically connected if and only if each base change to a finite separable extension of k is connected (`geometricallyConnected_iff_forall_finite_separable`, Tag 0389). The forward implication is immediate. For the converse the proof works over the separable closure, using the finite intermediate field levels. The comparison maps from the separable-closure base change to finite levels are integral, open and surjective. Every quasi-compact open upstairs descends to a finite level, so each open neighbourhood of a point contains the whole fibre through it of some finite-level map, and the finite-level connectedness rules out a nontrivial clopen decomposition upstairs. Connectedness over the separable closure gives the desired geometric connectedness.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0389](https://stacks.math.columbia.edu/tag/0389) | `geometricallyConnected_iff_forall_finite_separable` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.4.5 | `geometricallyConnected_iff_forall_finite_separable` | more general |
| EGA | IV 4.5.17 | `geometricallyConnected_iff_forall_finite_separable` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedFiniteSeparable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
