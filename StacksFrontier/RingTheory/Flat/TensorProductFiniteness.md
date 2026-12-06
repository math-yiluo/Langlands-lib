# Finiteness of a tensor product with mixed coefficient rings

Module `StacksFrontier.RingTheory.Flat.TensorProductFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `R`-algebra `A`, a finite `A`-module `M` and a finite `R`-module `N`, `Module.Finite.tensorProduct_right` proves that `M ⊗_R N` is finite over `A`. This follows from finiteness after extension of scalars and comparison with `M ⊗_A (A ⊗_R N)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/TensorProductFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
