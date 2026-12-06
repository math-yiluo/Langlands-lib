# Separatedness descends for a model over a stage

Module `StacksFrontier.AlgebraicGeometry.ProperLimitStage.SeparatedModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be a cofiltered diagram of schemes, indexed by `I : Type u` with morphisms in the same universe, with affine transition maps and a limit cone, and let Z be a scheme over D(i₀), where D(i₀) and Z are quasi-compact and quasi-separated. `exists_isSeparated_overPullback_of_isLimit` proves that if the base change of Z to the limit is separated over the limit, then the base change of Z along some `i ⟶ i₀` is separated over D(i). The proof regards the structure map as a morphism to the terminal object of the slice, applies the descent theorem for separated morphisms (`exists_isSeparated_baseChange_of_isLimit`), and identifies the terminal target after base change.

Independently, `finitePresentation_overPullbackObj` shows that the structure map of a slice object stays of finite presentation after any base change, by the pullback criterion.

The module docstring announces further results (proper and separated models of finite presentation over a stage, over the Noetherian approximation of an affine base and over an affine base) that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperLimitStage/SeparatedModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isProper_finitePresentation_baseChange_of_isAffine`, `AlgebraicGeometry.exists_isProper_finitePresentation_model_of_isLimit`, `AlgebraicGeometry.exists_isProper_model_baseChange_specAdjoinFinsetDiagram`, `AlgebraicGeometry.exists_isProper_overPullbackObj_of_isLimit_of_isNoetherian`, `AlgebraicGeometry.exists_isSeparated_finitePresentation_baseChange_specAdjoinFinsetDiagram`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
