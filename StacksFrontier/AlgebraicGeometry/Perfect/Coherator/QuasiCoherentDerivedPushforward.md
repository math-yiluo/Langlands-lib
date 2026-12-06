# Affine-local reduction for quasi-coherence of derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Perfect.Coherator.QuasiCoherentDerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.PreservesQuasicoherentOnAffineTarget` is the proposition that `Rf_*` (`RingedSpace.derivedPushforward`) carries every object of `D(𝒪_X)` with quasi-coherent cohomology sheaves to one with quasi-coherent cohomology sheaves, for every quasi-compact quasi-separated morphism `f : X ⟶ S` with affine target. `AlgebraicGeometry.PreservesQuasicoherentOnCompactTarget` makes the same assertion for quasi-compact quasi-separated targets, so `PreservesQuasicoherentOnAffineTarget.of_compactTarget` deduces the affine assertion from it.

`AlgebraicGeometry.isQuasicoherent_derivedPushforward_of_affineTarget` deduces the conclusion for a quasi-compact quasi-separated `f : X ⟶ S` with arbitrary target from the affine assertion. For each affine open `V ⊆ S`, the restriction `f⁻¹(V) ⟶ V` is quasi-compact and quasi-separated with affine target; restricting the input to the open `f⁻¹(V)` keeps its cohomology quasi-coherent, and derived pushforward commutes with restriction to `V` because the square of open immersions is a pullback. So the cohomology sheaves of the output are quasi-coherent on every affine open, hence quasi-coherent. `AlgebraicGeometry.isQuasicoherent_derivedPushforward_of_compactTarget` composes the two reductions. Both theorems take the respective target assertion as a hypothesis.

The module docstring also announces an unconditional form for an affine morphism (Stacks Tag 08D5 part (1)); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Coherator/QuasiCoherentDerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isQuasicoherent_derivedPushforward_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
