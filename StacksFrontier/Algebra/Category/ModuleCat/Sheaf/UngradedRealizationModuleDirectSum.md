# The underlying module of an ungraded realization as a coproduct

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedRealizationModuleDirectSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative graded algebra of module presheaves over a ring sheaf `R`. Given a map `β` from the total ring presheaf of `A` to a ring sheaf `T`, a compatible map `σ : R ⟶ T`, and a map from a total module to a `T`-module with scalars restricted along `β`, `Stacks.GradedModule.directSumHom` reads the map as an `R`-linear map out of the sectionwise sum of the homogeneous pieces. The formulas for `totalSections` give additivity, scalar compatibility and compatibility with restriction. The comparison inherits local injectivity and surjectivity from the original map. The module docstring also describes an identification of the underlying `R`-module with the sheafified direct sum for any locally bijective such map; it is not in this file.

For a graded module sheaf `M` over a commutative graded algebra sheaf, `SheafOfModules.GradedModule.coprodIsoUngradedSheaf` identifies the coproduct of the nonnegative pieces with the `R`-module underlying the ungraded sheaf, assuming the negative pieces are zero. The map `coprodDirectSumHom` includes the nonnegative degrees and then applies the module sheafification unit. The inclusion is bijective sectionwise by the vanishing hypothesis and the unit is locally bijective. Sheafification therefore gives the isomorphism. The result uses a common section universe, ring sheafification, weak abelian-group sheafification, and the local-bijectivity characterizations for both.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModuleDirectSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedModule.directSumIsoUngradedSheaf`, `Stacks.GradedModule.directSumIsoRestrictScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
