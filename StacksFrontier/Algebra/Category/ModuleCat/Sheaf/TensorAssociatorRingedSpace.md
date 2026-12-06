# Associativity of the tensor product of module sheaves on a ringed space

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAssociatorRingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space `X : RingedSpace.{u,u}` and module sheaves in universe `u`, `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheaf05NA` and `assoc05NA` give the tensor product of Tag 05NA and its associator over the ring sheaf used for Tag 01CB. The lemma `tensorSheaf_eq'` identifies the binary tensor products, and `tensorSheaf_assocLeft_eq` and `tensorSheaf_assocRight_eq` apply this comparison twice to match the two bracketings of a triple. Transporting `assoc05NA` through those equalities gives `tensorSheafAssociator`, the isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)` for the Tag 01CB tensor. The file proves no formula of its own on sections; on local pure tensors the Tag 05NA associator is the rebracketing (m ⊗ n) ⊗ p ↦ m ⊗ (n ⊗ p) by `Stacks.SheafOfModules.tensorSheafAssociator_hom_val_app_tmul`. The module docstring also lists the inverse isomorphism under its own name; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAssociatorRingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorStalkRingedSpace.tensorSheafAssociator'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
