# Spreading geometric connectedness from the generic fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyConnectedFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_open_geometricallyConnected_restrict` is Tag 055G granted Tag 0559: it takes as a hypothesis `H : GeometricallyIrreducibleAfterShrinking`, the conclusion of Tag 0559. For `f : X ⟶ Y` locally of finite type and quasi-compact, with `Y` irreducible, generic point η and geometrically connected fibre over η, it gives a nonempty open `V` of `Y` with `GeometricallyConnected (f ∣_ V)`.

The proof passes to the reduction of `Y`, and then to a finite étale surjective cover of a nonempty open of it over which the irreducible components of the generic fibre are geometrically irreducible; the cover is reduced and irreducible. The number of geometric connected components of the fibres is unchanged along both base changes. Over the cover, the closures in `X` of the generic components cover the nearby fibres, are geometrically irreducible fibrewise after shrinking by `H`, and, by generic flatness, the closures of two meeting generic components still meet in every nearby fibre. Each nearby fibre over a separable closure is then covered by finitely many irreducible closed sets linked by the same chains of intersections as the generic components, hence connected. The open found on the cover is carried back to `Y` by open maps.

`geometricallyConnected_iff_numGeometricConnectedComponents_eq_one` (Tag 055F): the fibre of `f` at `y` is geometrically connected if and only if `numGeometricConnectedComponents f y = 1`; both say that its base change to a separable closure of κ(y) is connected.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.2 | `geometricallyConnected_iff_numGeometricConnectedComponents_eq_one` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricallyConnectedFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
