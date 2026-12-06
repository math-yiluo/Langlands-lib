# Recovering a complex from its total DG module over the base ring

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroBaseForget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `DifferentialGradedModule.degreeZeroTotalForgetSelfIso` identifies the composite of `degreeZeroTotalFunctor R R` and the forgetful functor to complexes with the identity functor on cochain complexes of R-modules. In the middle category the coefficient algebra is R placed in degree zero, while the module need not be concentrated in degree zero.

The general totalization comparison recovers each graded piece with scalars restricted along R → R. This map is the identity, so the restriction comparison applied degreewise gives the natural isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DegreeZeroBaseForget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
