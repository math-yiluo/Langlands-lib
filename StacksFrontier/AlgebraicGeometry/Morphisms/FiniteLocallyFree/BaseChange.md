# Base change of finite locally free morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Finite local freeness of a scheme morphism persists under arbitrary base change.

`Stacks.Morphisms.isFiniteLocallyFree_isStableUnderBaseChange` registers this as an instance on the library’s `IsFiniteLocallyFree` morphism property, so it applies to any Cartesian square. The proof uses the characterization by finiteness, flatness, and local finite presentation, each of which is stable under base change.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KD](https://stacks.math.columbia.edu/tag/02KD) | `isFiniteLocallyFree_isStableUnderBaseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
