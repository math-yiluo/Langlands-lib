# Base change of pointed dévissage data

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.BaseChangeAt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `h : S' ⟶ S` have affine source, let `pX : X' ⟶ X` and `f' : X' ⟶ S'` form a cartesian square over `f : X ⟶ S` and `h`, let the inverse image of `F` along `pX` be identified with `F'`, and let `x' ∈ X'` satisfy `pX x' = x` and `h (f' x') = f x`, with `h` inducing an isomorphism of residue fields at `f' x'`.

- `exists_completeDevissageAt_baseChange`: given a nonempty complete dévissage of `F` at `x` and a nonempty complete dévissage `D'` of `F'` over `f' x'` whose chain is a stagewise base change of the original one (`ChainIsBaseChange`), there is a complete dévissage of `F'` at `x'` whose underlying dévissage is `D'` and whose distinguished points lie over the original ones.
- `PointedStageIsBaseChange` records that the distinguished points of a base-changed stage (in `X'`, the closed subscheme and the smooth scheme) map to those of the original stage; `PointedChainIsBaseChange` asks this at every stage.

The proof goes stage by stage: the stage is carried to the canonical fibre product, where the pointed one-step base change (`OneStepDevissageAt.exists_baseChange`) supplies the points above the original ones, using the residue-field isomorphism. The distinguished point of the smooth scheme of one stage is the source point of the next.

The base-changed chain must be supplied; the result does not construct it and does not cover the empty dévissage. The module docstring also announces a relation saying that a complete dévissage at a point is a base change of another, and the construction of Stacks 05HK; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/BaseChangeAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 20 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CompleteDevissageAt.IsBaseChange`, `AlgebraicGeometry.CompleteDevissageAt.exists_isBaseChange`, `AlgebraicGeometry.CompleteDevissageAt.isFiniteType_of_iso_pullback`, `AlgebraicGeometry.CompleteDevissageAt.isQuasicoherent_of_iso_pullback`, `AlgebraicGeometry.CompleteDevissageAt.locallyOfFiniteType_of_isPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
