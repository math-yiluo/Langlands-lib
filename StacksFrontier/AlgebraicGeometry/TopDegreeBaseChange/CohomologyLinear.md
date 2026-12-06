# Base-ring linearity of global sections and cohomology

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.CohomologyLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure map of a scheme X over Spec R gives an R-algebra structure on Γ(X,O_X), `baseSectionsAlgebra` (not a global instance). `linear_moduleGlobalSections`: global sections of module sheaves is R-linear relative to this structure and the R-linear structure `AlgebraicGeometry.modulesLinear` on module sheaves: evaluating scalar multiplication of a sheaf morphism on the top open gives scalar multiplication by the corresponding global function. `linear_rightDerived_moduleGlobalSections`: the right-derived functors of global sections inherit R-linearity in every natural degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CohomologyLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
