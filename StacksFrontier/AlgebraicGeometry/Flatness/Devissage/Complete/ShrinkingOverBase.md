# The base of a dévissage chain is affine

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.ShrinkingOverBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `DevissageChain` of the library, `isAffine_of_devissageChain` proves that the base scheme is affine. It reads the base-affineness field from the first one-step stage, whether the chain consists of that stage alone or continues. The standard shrinking of a complete dévissage at a point over a standard open neighbourhood of the image of the point, with its stagewise base-change property, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingOverBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.NonemptyCompleteDevissageAt.exists_standardShrinking_base`, `AlgebraicGeometry.opensRange_eq_preimage_of_isPullback`, `AlgebraicGeometry.pointedChainIsStandardRestriction_of_baseChange`, `AlgebraicGeometry.pointedStageIsStandardRestriction_of_baseChange`, `AlgebraicGeometry.stageIsStandardRestriction_of_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
