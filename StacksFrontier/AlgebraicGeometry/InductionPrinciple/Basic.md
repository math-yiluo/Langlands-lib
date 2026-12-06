# Induction on quasi-compact opens

Module `StacksFrontier.AlgebraicGeometry.InductionPrinciple.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`induction_isCompact_open` is the induction principle of Tag 08DR: on a quasi-separated scheme X, a property P of the opens of X holds on every quasi-compact open if it holds for every affine open and, for a quasi-compact open U and an affine open V, passes from U, V and U ⊓ V to U ⊔ V. X itself need not be quasi-compact, and P is a property of all opens, not only of the quasi-compact ones.

The proof writes the quasi-compact open as a finite union of affine opens and inducts on that family. To apply the union step, the intersection of the union so far with the new affine open is quasi-compact, by quasi-separatedness, and lies inside the new affine open, so it is covered by finitely many basic opens there (`exists_finset_basicOpen_of_isCompact`). Intersections of basic opens of one affine open are again basic, so a second induction on finite families of basic opens proves the property on the intersection. `isCompact_biSup`: a finite union of quasi-compact opens is quasi-compact.

The clause for X itself that the module docstring announces is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DR](https://stacks.math.columbia.edu/tag/08DR) | `induction_isCompact_open` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InductionPrinciple/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.InductionPrinciple.induction_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
