# Tensor product of modules in a universe above the ring's

Module `StacksFrontier.Algebra.Category.ModuleCat.Monoidal.LargeUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

For a commutative ring `R : Type u`, the category `ModuleCat.{max u v} R` has the ordinary tensor product of modules and unit `ULift.{v} R`. The instance `ModuleCat.liftedModuleMonoidalStruct` uses the tensor associator and the ordinary unitors after identifying the lifted ring with `R`. `ModuleCat.liftedModuleMonoidal` proves coherence. The symmetry is tensor-factor exchange (`ModuleCat.liftedBraiding`, `ModuleCat.liftedModuleSymmetric`), and `ModuleCat.liftedModuleMonoidalPreadditive` states that tensoring is additive in each argument. Naturality, coherence and additivity are verified on pure tensors.

`ModuleCat.liftedModuleMonoidalClosedHomEquiv` sends a map `M ⊗ N ⟶ P` to the map `N ⟶ Homᵣ(M,P)` given by `n ↦ (m ↦ f(m ⊗ n))`. The inverse extends the corresponding bilinear map to the tensor product. The instance `ModuleCat.liftedModuleMonoidalClosed` assembles this into an adjunction, with internal Hom given by the linear coyoneda functor.

## Watch for

The unit is the lifted ring, and the instances have priority 100. The file does not compare this monoidal structure with the ordinary-unit structure in the ring’s own universe. The module docstring also lists a definition of the tensor product as a bifunctor; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Monoidal/LargeUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `ModuleCat.moduleTensorLarge`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
