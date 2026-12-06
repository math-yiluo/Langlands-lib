# Joining a pointed stage to dévissage of its cokernel

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Join`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The last step of the proof of Stacks 05HR: joining a one-step dévissage to a complete dévissage of its cokernel.

- `exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage`: let `D` be a one-step dévissage of `F/X/S` at `x`, with smooth scheme `Y` and distinguished point `y`, and `α` a map from a free module of rank `r` on `Y` to the direct image of its module that is an isomorphism over the residue field of the generic point of the distinguished fibre. Let `jY : Y ⟶ X₁` be an open immersion with `jY ≫ f₁ = g` for some `f₁ : X₁ ⟶ S` locally of finite type, and `F₁` a quasi-coherent `𝒪_{X₁}`-module of finite type whose inverse image along `jY` is isomorphic to the cokernel of `α`. If `F₁/X₁/S` has a complete dévissage at `jY y`, then the pullback of `F` has a complete dévissage at `x` over elementary étale neighbourhoods of `x` and of `f x`; they are in fact open subschemes.

If the complete dévissage of `F₁` is empty, `F₁` is zero, the cokernel of `α` is zero and `D` with `α` is already a complete dévissage of length one. Otherwise the dévissage of `F₁` is shrunk so that its source lies in `Y` (Stacks 05HM), `D` is shrunk to match it over a standard open of `S` inside its base (Stacks 05HA), the shrunk `D` becomes the first stage of a chain, the dévissage of the cokernel is base-changed to the stage's smooth scheme (Stacks 05HK), and the two are joined.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Join.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
