# Alterations of integral schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.Alteration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An alteration of an integral target is a proper dominant morphism with integral source which is finite over a nonempty open of the target. `IsAlteration` defines this property of f : Y ⟶ X, for X integral: f is proper and dominant, Y is integral, and `f ∣_ U` is finite for some nonempty open U of X. The file does not prove existence of an alteration or compare different alterations.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AB0](https://stacks.math.columbia.edu/tag/0AB0) | `IsAlteration` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/Alteration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
