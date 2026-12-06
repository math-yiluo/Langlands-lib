# Base change of nonempty geometric dévissage chains

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Base change of a complete dévissage (Stacks 05HJ). Let `h : S' ⟶ S` with `S'` affine and `h s' = s`, let `pX : X' ⟶ X` be such that `X'`, `f' : X' ⟶ S'` form a cartesian square over `f : X ⟶ S` and `h`, and let `F'` be a module on `X'` with an isomorphism from the inverse image of `F` along `pX`.

- `exists_completeDevissage_baseChange`: every `NonemptyCompleteDevissage f F s` gives one of `F'/X'/S'` over `s'` together with a proof of `ChainIsBaseChange h pX` between the two chains.
- `StageIsBaseChange`: one stage is a base change of another: cartesian squares for the smooth schemes, the closed immersions and the finite morphisms, the module `G` of the new stage equal to the inverse image of the old one, equal ranks, and the free-module maps compatible with the affine base-change comparison of direct images. `ChainIsBaseChange` asks this at every stage.
- `cokernelIsoOfAlphaComparison` and `cokernelIsoOfStageIsBaseChange`: under such data the cokernel of the new free-module map is the inverse image of the old cokernel; so a zero final cokernel stays zero (`isZero_coker_of_stageIsBaseChange`).

One stage is handled by `OneStepDevissage.exists_baseChange_of_isPullback`, which takes the one-step base change over the fibre product and moves it to the given `X'`, and by `DevissageStage.baseChange`, whose free-module map `baseChangedAlpha` is the inverse image of the old one followed by the base-change comparison, invertible because the finite morphism is affine. Its distinguished point is the generic point of the new distinguished fibre (`OneStepDevissage.fiberGenericPoint`); this point lies over the old generic point (`pY_fiberι_genericPoint`), so the free-module map stays invertible over its residue field. Since inverse image preserves cokernels, the cokernel of each new stage carries the base-changed tail, and the chain is built by induction.

The result concerns chains over the base point only; it says nothing about a distinguished point of the source.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HJ](https://stacks.math.columbia.edu/tag/05HJ) | `exists_completeDevissage_baseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 32 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_completeDevissage_baseChange_pullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
