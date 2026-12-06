# Presheaves of modules form a monoidal closed category

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Closed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `C : Type u` with morphisms in universe `v`, let `R₀` be a presheaf of commutative rings with values in universe `max u v w`. The instance `PresheafOfModules.monoidalClosed` makes presheaves of modules in the same value universe monoidal closed. It packages the internal-Hom bijection `Hom(M ⊗ L,N) ≃ Hom(L,ihom(M,N))` and its naturality in `L` into a right adjoint to tensoring on the left by `M`. This is a statement about presheaves, not about the category of sheaves of modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/Closed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Tensor.ringSheafPresheafMonoidalClosed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
