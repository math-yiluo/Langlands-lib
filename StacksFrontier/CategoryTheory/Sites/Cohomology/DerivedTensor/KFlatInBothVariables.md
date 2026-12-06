# Transporting K-flatness between tensor orders

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.KFlatInBothVariables`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definitions `mapBifunctorBicomplexIsoOfNatIso` and `mapBifunctorIsoOfNatIso` carry a natural isomorphism of bifunctors to isomorphisms of their associated bicomplexes and, when they exist, their totals. The theorem `kFlat_of_natIso` transports K-flatness across this isomorphism, since each total complex tested for acyclicity is unchanged up to isomorphism.

For tensor of module sheaves, the braiding `sheafTensorBraiding` compares the bifunctor to its flip. Thus `kFlatLeft_of_kFlat` converts the K-flatness condition in the right slot to the corresponding one in the left slot. This application assumes weak sheafification, the local-bijection condition, additivity and the existence of the relevant totals. The module docstring also lists a symmetry isomorphism of bifunctors built from the monoidal structure on module sheaves; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/KFlatInBothVariables.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Tensor.sheafTensorFlipNatIso`, `Stacks.SheafOfModules.Tensor.sheafTensorFlipNatIso_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
