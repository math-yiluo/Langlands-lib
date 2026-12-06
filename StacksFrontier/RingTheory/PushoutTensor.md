# Tensoring a module across a pushout of rings

Module `StacksFrontier.RingTheory.PushoutTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A → B`, `A → A'`, `B → B'`, `A' → B'` be a pushout square of commutative rings (`Algebra.IsPushout A B A' B'`) and `M` a `B`-module. In the namespace `Stacks.Algebra.PushoutBaseChange`:

- `can` is the `A'`-linear map `A' ⊗_A M → B' ⊗_B M` sending `a' ⊗ m` to `algebraMap A' B' a' ⊗ m` (`can_tmul`, `can_one_tmul`); it is defined for any such square, pushout or not.
- `bijective_can`: for a pushout square, `can` is bijective, and `linearEquiv` is the resulting `A'`-linear equivalence.
- `isBaseChange_mk_one`: the `A`-linear map `m ↦ 1 ⊗ m` from `M` to `B' ⊗_B M` exhibits `B' ⊗_B M` as the base change of `M` along `A → A'`.

The proof compares `can` on pure tensors with an additive bijection `linearEquivAux` built from `TensorProduct.comm` and the base change `B' = B ⊗_A A'`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PushoutTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Algebra.PushoutBaseChange.linearEquiv_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
