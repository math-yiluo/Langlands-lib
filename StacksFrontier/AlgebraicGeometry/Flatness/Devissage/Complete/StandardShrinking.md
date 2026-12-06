# Data for a standard shrinking of a complete dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.StandardShrinking`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `StageIsStandardRestriction` relates a restricted stage to the original: open immersions on the closed and smooth schemes have principal images, the scheme maps commute, the module is identified with the restriction, and the free map restricts with its rank unchanged; the square of the two finite morphisms is not required to be cartesian. `PointedStageIsStandardRestriction` also matches the distinguished source, closed and smooth points. The inductive relation `PointedChainIsStandardRestriction` requires these comparisons at corresponding stages through the last one.

For a given nonempty complete dévissage at x, `StandardShrinking` (Tag 05HL) packages principal opens of the base and source containing f(x) and x, the restricted morphism and pulled-back module, and a complete dévissage of the restriction whose stages satisfy that relation. The file defines what qualifies as a standard shrinking; it does not assert that one exists for a prescribed neighbourhood.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HL](https://stacks.math.columbia.edu/tag/05HL) | `StandardShrinking` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/StandardShrinking.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
