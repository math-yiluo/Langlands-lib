# Tensor pullback and finite presentation of free sheaves

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ Y` and two `𝒪_Y`-module sheaves `F`, `G`, `Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso` gives `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G` by specializing the ringed-space tensor comparison. No flatness hypothesis is used.

`isFinitePresentation_free_of_finite` shows a free module sheaf on a finite index type `ι : Type u` is finitely presented, using the free generators and the empty relation set. `isFinitePresentation_unit` applies this to a singleton basis for `𝒪_X`. The module docstring announces descent of invertible modules through a cofiltered limit of schemes and further lemmas on tensor products; the file holds none of them, and the variables `D` and `c` it declares are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit_of_descent`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit_of_descent_of_isAffine_stage`, `Stacks.AlgebraicGeometry.ModuleLimits.fullyFaithful_of_exists_map_of_exists_isIso`, `Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_tensorSheaf`, `Stacks.AlgebraicGeometry.ModuleLimits.pullbackPullbackIso`, `Stacks.SheafOfModules.Invertible.isInvertible_of_tensor_iso_unit_right`, `Stacks.SheafOfModules.Invertible.tensorLeftFunctorSwap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
