# Data for the derived tensor of module sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Interface`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The abbreviations `AlgebraicGeometry.RingedSite.Modules` and `AlgebraicGeometry.RingedSite.DerivedModules` are the sheaves of modules on a ringed site and their unbounded derived category. The structure `DerivedTensorProduct` specifies a bifunctor `tensor` on that derived category, with natural comparison isomorphisms to ordinary total tensor for K-flat representatives, including each one-sided K-flat case (`comparison`, `comparisonRight`, `comparisonLeft`, the one-sided ones agreeing with `comparison` when both factors are K-flat). It also carries a natural comparison map `toTensor` to ordinary total tensor for arbitrary cochain representatives, agreeing with the one-sided isomorphism when the relevant factor is K-flat.

The field `commShift₂` gives coherent commutation with integer shifts in both slots, with the sign (−1)^(pq) for interchanging shifts by p and q, and `exact_left`, `exact_right` give triangulated exactness in each slot at the shift data so obtained; these three fields are registered as instances. This is a specification, not an existence result for the structure. The site, sections and derived category use the indicated universe parameters; sheafification, the local-bijection condition, additivity and existence of tensor totals are assumed. The module docstring announces consequences of the fields (the characterization of the comparisons through K-flat resolutions and a unit isomorphism); these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Interface.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 21 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.DerivedTensorProduct.commShift_left`, `Stacks.SheafOfModules.DerivedTensorProduct.commShift_right`, `Stacks.SheafOfModules.DerivedTensorProduct.comparisonLeft_comp_augmentation`, `Stacks.SheafOfModules.DerivedTensorProduct.comparisonLeft_eq_of_resolution`, `Stacks.SheafOfModules.DerivedTensorProduct.comparisonRight_comp_augmentation`, `Stacks.SheafOfModules.DerivedTensorProduct.comparisonRight_eq_of_resolution`, `Stacks.SheafOfModules.DerivedTensorProduct.toTensor_comp_augmentations`, `Stacks.SheafOfModules.DerivedTensorProduct.toTensor_eq_comparison`, `Stacks.SheafOfModules.DerivedTensorProduct.toTensor_eq_of_resolutions`, `Stacks.SheafOfModules.DerivedTensorProduct.unitIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
