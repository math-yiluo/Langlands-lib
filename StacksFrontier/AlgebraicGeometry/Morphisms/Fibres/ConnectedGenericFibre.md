# Connectedness of the generic fibre over a discrete valuation ring

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.ConnectedGenericFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be connected and flat over the spectrum of a discrete valuation ring R. If the closed fibre is reduced, `connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint` proves that the ordinary generic fibre is connected (Tag 055J).

On an affine chart the generic locus is localization at a uniformizer. Flatness makes this open dense, and reducedness of the closed fibre makes the uniformizer ideal radical. A clopen subset of the generic locus is represented by an idempotent after localization. Clearing denominators and using radicality lifts the idempotent to the chart, so the closure of that clopen subset is clopen. On the whole scheme the same conclusion is checked on affine charts; a nontrivial clopen in the generic locus would give one in connected X. The generic locus identifies with the fibre over the zero prime.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [055J](https://stacks.math.columbia.edu/tag/055J) | `connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 15.5.6 | `connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint` | more general |
| EGA | IV 18.9.7 | `connectedSpace_fiber_bot_of_isReduced_fiber_closedPoint` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/ConnectedGenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
