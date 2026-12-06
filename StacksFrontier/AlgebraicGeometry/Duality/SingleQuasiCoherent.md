# A quasi-coherent sheaf in one cohomological degree

Module `StacksFrontier.AlgebraicGeometry.Duality.SingleQuasiCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an 𝒪_X-module F with quasi-coherence and any integer n, `Stacks.Duality.singleQuasiCoherent` views F placed in degree n as an object of D_QCoh(X) in the chosen derived-category model. Its cohomology is F in degree n and zero otherwise, hence quasi-coherent in every degree. `Stacks.Duality.singleQuasiCoherent_obj` identifies the underlying derived object with the value of `DerivedCategory.singleFunctor`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/SingleQuasiCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
