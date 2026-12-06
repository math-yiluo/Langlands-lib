# Total tensor complexes and descent through homotopy

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For module sheaves over a sheaf of commutative rings, `tensorComplex` takes the direct-sum total of the termwise sheaf tensors, using the sign (−1)^p for the second differential in bidegree (p,q). The sheaf construction uses weak sheafification of abelian groups and the local-bijection condition; `hasMapBifunctor_sheafTensor` supplies the needed totalization coproducts. The instance `presheafOfModules_monoidalPreadditive` makes the tensor product of presheaves of modules over a presheaf of commutative rings additive in each variable, checked objectwise.

For a general bifunctor additive in both variables and admitting all the relevant totals, each fixed-factor totalization is additive. With the first complex fixed, `bifunctorPhi` descends totalization through chain homotopy, `bifunctorPhiFactors` compares the quotient routes, and `bifunctorXi` supplies shift compatibility. The operation `Ψcoch` transports cochains of degree n on the summand of first degree p with sign (−1)^(np). It preserves composition, the differential on cochains, and the cochains of cochain maps. These are inputs for a mapping-cone comparison; the file does not prove that `bifunctorPhi` is triangulated, and its module docstring also announces complex-level functors with one tensor factor fixed, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/TotalComplexDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 14 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Tensor.leftTensorComplex`, `Stacks.SheafOfModules.Tensor.quotF`, `Stacks.SheafOfModules.Tensor.rightTensorComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
