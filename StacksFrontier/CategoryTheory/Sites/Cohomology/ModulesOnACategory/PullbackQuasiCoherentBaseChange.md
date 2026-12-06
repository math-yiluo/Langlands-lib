# Derived extension as base-change data

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.PullbackQuasiCoherentBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of rings `ψ : R ⟶ S` with commutative multiplication at both ends, `dBaseChange` is total left derived extension of scalars `D(R) ⥤ D(S)`, and `dBaseChangeAdj` shows it is left adjoint to derived restriction `dRestrictScalars ψ`. For a presheaf `O` of rings with commutative section rings, `baseChangeDataOfComm` assembles these into base-change data `BaseChangeData O` along every restriction arrow, in an arbitrary module universe. Composition is obtained from the composition isomorphism `dRestrictCompIso` for derived restriction by taking adjoint mates (conjugates).

The module docstring also announces base change along the structure maps of a morphism of ringed topoi, the independence of the cartesian condition from the base-change data, and preservation of cartesian objects by derived pullback; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/PullbackQuasiCoherentBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.ModulesOnACategory.PullbackQuasiCoherentBaseChange.comparison_eq_leftAdjointUniq`, `Stacks.ModulesOnACategory.PullbackQuasiCoherentBaseChange.isQC_Lpullback_of_comm`, `Stacks.ModulesOnACategory.PullbackQuasiCoherentBaseChange.isQC_Lpullback_of_structureBaseChange`, `Stacks.ModulesOnACategory.PullbackQuasiCoherentBaseChange.isQC_iff_of_baseChangeData`, `Stacks.ModulesOnACategory.PullbackQuasiCoherentBaseChange.qcPullbackOfComm`, `Stacks.ModulesOnACategory.PullbackQuasiCoherentBaseChange.structureBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
