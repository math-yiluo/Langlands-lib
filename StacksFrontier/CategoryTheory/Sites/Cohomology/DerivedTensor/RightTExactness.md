# Changing the packaging of a derived tensor product

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.RightTExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site with all universes equal, `toRingedSiteDerivedTensorProduct` reads a derived tensor product datum `Stacks.SheafOfModules.DerivedTensorProduct` on the site as a datum `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct` indexed by its structure sheaf alone. The two presentations use the same tensor functor and the same K-flatness condition. The construction transfers the comparison maps and their naturality, shift compatibility and exactness data without changing them. The module docstring announces right t-exactness of the derived tensor product (the cohomology of `K ⊗^L L` vanishes above `a + b`); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.DerivedTensorProduct.isBoundedAboveBy_tensor`, `Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
