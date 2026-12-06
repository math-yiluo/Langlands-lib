# Comparing geometric and algebraic fibre supports in a stage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.FiberSupportDictionary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The conditions of a one-step dévissage `(Z, Y, i, π, 𝒢)` of `F/X/S` that mention the fibre module, read on the rings of global sections `Γ(S, ⊤) → Γ(Y, ⊤)`, with `Γ(𝒢, ⊤)` a module over `Γ(Y, ⊤)` through `π`.

- `OneStepDevissage.topologicalKrullDim_fiber_eq_topologicalKrullDim_supp` and `OneStepDevissage.relativeDimension_eq_topologicalKrullDim_supp`: every fibre of `Spec Γ(Y, ⊤) → Spec Γ(S, ⊤)` has dimension, and `Algebra.relativeDimension Γ(S, ⊤) Γ(Y, ⊤)` equals, the dimension of the support of `F` on the fibre over `s`. Both come from the dimension condition on all fibres of the smooth morphism.
- `OneStepDevissage.mem_fiberSupport_lowerPrime` and `OneStepDevissage.topologicalKrullDimAt_fiberSupport_lowerPrime`: for points `z ∈ Z`, `y ∈ Y` with `i z = x`, `π z = y`, and `x` in the support of the fibre of `F`, the prime of `y` lies in the part of the support of `Γ(𝒢, ⊤)` over the prime `r` of `f x`; if moreover `π⁻¹{y} = {z}`, the local dimension there equals the local dimension of the fibre support of `F` at `x`. The comparisons go along the closed immersion `i` and the finite morphism `π`.
- `OneStepDevissageAt.lowerPrime_mem_fiberSupport`, `OneStepDevissageAt.topologicalKrullDim_supp_eq_support` and `OneStepDevissageAt.relativeDimension_eq_support`: for a one-step dévissage at `x`, the same statements in terms of the support of the fibre module over the fibre ring `κ(r) ⊗ Γ(Y, ⊤)`; the last gives the relative dimension as the local dimension of that support at the prime of `y`.

`OneStepDevissage.algebraFinite` and `OneStepDevissage.algebraClosedImmersion` are the algebra structures induced by `π` and `i`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/FiberSupportDictionary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.OneStepDevissageAt.topologicalKrullDim_fiber_eq_support`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
