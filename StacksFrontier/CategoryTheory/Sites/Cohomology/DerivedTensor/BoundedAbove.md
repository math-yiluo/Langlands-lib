# Flat module sheaves as an object property

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BoundedAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The abbreviation `flatModules` reads flatness as an object property of the module sheaves on a small ringed site, with site and section data sized in one universe and the stated sheafification and local-bijection hypotheses. The instance `containsZero_flatModules` witnesses that this property contains a zero object, using flatness of a zero module sheaf. The module docstring announces the right t-exactness of the derived tensor product and the results leading to it; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BoundedAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.DerivedTensor.RingedSite.derivedTensorProductIso`, `Stacks.DerivedTensor.RingedSite.exists_kFlat_isStrictlyLE_representative`, `Stacks.DerivedTensor.RingedSite.isLE_derivedTensorProduct`, `Stacks.DerivedTensor.RingedSite.isLE_derivedTensorProductFunctor`, `Stacks.DerivedTensor.RingedSite.isStrictlyLE_mapBifunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
