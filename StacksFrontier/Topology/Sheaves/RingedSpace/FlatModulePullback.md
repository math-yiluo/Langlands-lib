# Pullback of modules along a flat morphism is exact

Module `StacksFrontier.Topology.Sheaves.RingedSpace.FlatModulePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces in `RingedSpace.{u, u}` and f^* = `modulePullback f` the pullback of sheaves of modules, the left adjoint of f_*. Flatness is the library's `AlgebraicGeometry.IsFlat f`: for every x ∈ X, the stalk map 𝒪_{Y,f(x)} ⟶ 𝒪_{X,x} is flat (`IsFlatAt f x`).

## Main results

- `Stacks.RingedSpace.flat_stalkRingMap_iff`: the germ map `stalkRingMap f x`, between the `RingCat`-valued stalks over which sheaves of modules are stated, is flat if and only if the `CommRingCat`-valued stalk map `f.hom.stalkMap x` is. The two differ by the isomorphisms `ringStalkCommIso`, and flatness of a ring map is unchanged by composing with bijections.
- `Stacks.RingedSpace.preservesFiniteLimits_stalkBaseChange_of_isFlatAt`: if f is flat at x, base change `stalkBaseChange f x` along the germ map preserves finite limits (Mathlib's `ModuleCat.preservesFiniteLimits_extendScalars_of_flat`).
- `RingedSpaceModuleAdjunction.preservesMonomorphisms_modulePullback_of_isFlat`: if f is flat, f^* preserves monomorphisms. Monomorphisms are detected on stalks, and by `stalkModulePullbackFunctorIso` (Tag 0098) the stalk of f^* at x is the stalk at f(x) followed by base change along the germ map, both of which preserve monomorphisms.
- `preservesHomology_modulePullback_of_isFlat` and `preservesFiniteLimits_modulePullback_of_isFlat`: if f is flat, f^* preserves homology and finite limits. As a left adjoint f^* preserves cokernels, so with monomorphisms it preserves homology, hence finite limits.

These are theorems, not instances: each takes flatness of f as an explicit hypothesis. Flatness of a morphism of ringed spaces is Tag 02N3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RingedSpace/FlatModulePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
