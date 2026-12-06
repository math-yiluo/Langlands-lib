# Tensor product sheaves on a ringed space

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorConstructionsAgree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space X and sheaves of modules in the same universe as the carrier and the rings, `Stacks.TensorSheafDedup.tensorSheaf_eq` identifies the tensor product objects formed using the ringed-space sheaf condition and the sheaf condition recovered from its structure ring sheaf. The presheaf of rings is the same and the equality is definitional.

For maps of the two module sheaves, `tensorSheafMap_eq_sheafifyMap` identifies their induced tensor-product map with sheafification of the monoidal tensor of the underlying presheaf maps, by the bifunctor's action on morphisms.

The module docstring also announces the presheaf-level comparisons, the equality of the two sheafification functors and a monoidal structure with this tensor product; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorConstructionsAgree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.TensorSheafDedup.exists_monoidalCategory_tensorSheaf`, `Stacks.TensorSheafDedup.presheafTensor_eq_monoidalTensorObj`, `Stacks.TensorSheafDedup.presheafTensor_eq_tensorObj`, `Stacks.TensorSheafDedup.sheafify_eq`, `Stacks.TensorSheafDedup.structureSheafRing_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
