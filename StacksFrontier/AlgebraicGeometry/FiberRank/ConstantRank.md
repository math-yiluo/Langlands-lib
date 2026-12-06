# Fibre rank and finite local freeness of prescribed rank on an open

Module `StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module finite locally free of rank r, `fiberRank_eq_of_isFiniteLocallyFreeOfRank` shows that its fibre rank is r at every point. Conversely, if a module is finite locally free and its fibre rank is r at each point of an open U, `isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq` shows that its restriction to U is finite locally free of rank r. A member of a local free basis containing a point of U has as many generators as the fibre rank there, and its trivialization restricts to one over its intersection with U. If the same module is finite locally free of two ranks r and s, any point x of the scheme gives r = s (`isFiniteLocallyFreeOfRank_unique`).

The pullback form of the second statement, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 6.10 | `isFiniteLocallyFreeOfRank_unique` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiberRank/ConstantRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_pullback_of_fiberRank_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
