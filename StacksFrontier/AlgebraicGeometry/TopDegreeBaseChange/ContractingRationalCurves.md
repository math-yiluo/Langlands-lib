# First structure-sheaf cohomology and higher direct image

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ContractingRationalCurves`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines two degree-one objects: `firstDirectImageStructureSheaf f`, the first higher direct image `R¹ f_* 𝒪_X` of the structure sheaf of the source of `f : X ⟶ Y`, a module sheaf on `Y`, and `firstCohomologyStructureSheaf Z`, the first structure-sheaf cohomology `H¹(Z, 𝒪_Z)` of a scheme, a module over `Γ(Z, ⊤)`. Both use the integer-indexed right-derived functors `rightDerivedPlus`. The module docstring announces results on the vanishing of these objects, on fibres and under base change, that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/ContractingRationalCurves.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.FirstDirectImageCommutesBaseChange`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.exists_isOpen_isZero_restrict_firstDirectImage_of_isZero_cohomologyOne_fiber`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.exists_isOpen_isZero_restrict_of_isZero_stalk`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isProper_fiberToSpecResidueField`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_cohomologyOne_fiber_of_isZero_pullback`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_firstDirectImage_structureSheaf_restrict`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_pullback_firstDirectImage_iff`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_pullback_fromSpecResidueField_of_notMem_supp`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.notMem_supp_iff_isZero_stalk`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.notMem_supp_of_isZero_pullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
