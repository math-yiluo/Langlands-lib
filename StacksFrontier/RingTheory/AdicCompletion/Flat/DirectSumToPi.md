# A completed direct sum inside the product

Module `StacksFrontier.RingTheory.AdicCompletion.Flat.DirectSumToPi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an I-adically complete ring R, the map `AdicCompletion.directSumToPi` extends the coordinate maps to the completed direct sum of copies of R, with values in the product. For each n, only finitely many coordinates of an element obtained this way lie outside Iⁿ (`coordinate_support_finite`). This follows by representing its level-n component by an element of the direct sum and comparing evaluations.

The theorem `AdicCompletion.universallyInjective_directSumToPi` proves universal injectivity when R is moreover Noetherian. Since the product of copies of R is then flat, it suffices to check injectivity modulo finitely generated ideals J. A key step assembles a tuple with the stated finite-support condition modulo each Iⁿ into an element of the completion, and uses finite generation to control membership in an ideal times the completed module.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05BC](https://stacks.math.columbia.edu/tag/05BC) | `AdicCompletion.universallyInjective_directSumToPi` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/Flat/DirectSumToPi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
