# Relative and absolute tensor over the degree-zero base

Module `StacksFrontier.RingTheory.Dualizing.BaseRingAbsoluteTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `B` a differential graded `R`-algebra, `K` a right differential graded module over `baseAlgebra R` (the ring `R` in degree zero) and `M` a differential graded `(baseAlgebra R, B)`-bimodule. `baseAbsBalanceIso` identifies the relative tensor product `Bimodule.tensorObj M K` with the absolute tensor product `absoluteTensorModule K M.rightModule` of the underlying complexes over `R`, as differential graded `B`-modules.

`leftAction_v_coe_eq_smul` shows that the left action on `M` is scalar multiplication, since by `baseLeftAction_unique` the scalar action is the only one; on `K` the scalar-tower condition does the same. So the balancing relation `(r x) ⊗ y = x ⊗ (r y)` already holds in the tensor product over `R`, and `baseAbsBalanced` is the pure tensor map as a balanced bilinear map. `baseAbsForward` is the map it induces out of the relative tensor product (`baseAbsForward_pure` evaluates it on pure tensors), and `baseAbsInverse` is induced by the universal pure tensors `baseAbsPure`. Both composites are identities on pure tensors. This compares tensor products of differential graded modules; nothing derived is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/BaseRingAbsoluteTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
