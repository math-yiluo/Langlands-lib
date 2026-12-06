# Shrinking a nonempty complete dévissage inside a source neighbourhood

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.ShrinkingSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a pointed dévissage chain at x over f(x) and an open U containing x, `exists_shrinkingPlan_source` constructs a shrinking plan whose principal source open is contained in U. The proof follows the chain, using the source-neighbourhood shrinking step for the first stage and compatible plans for the remaining stages.

The theorem `exists_standardShrinking_source` realizes such a plan as a standard shrinking of a given nonempty complete dévissage, with source still contained in U. It pulls back the module to the chosen open and uses the restricted-chain realization. This is the source-shrinking case of Tag 05HM.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HM](https://stacks.math.columbia.edu/tag/05HM) | `exists_standardShrinking_source` | source_shrinking |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
