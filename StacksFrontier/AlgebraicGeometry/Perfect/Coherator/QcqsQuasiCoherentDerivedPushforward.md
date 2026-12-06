# Quasi-coherence of derived pushforward on quasi-compact targets

Module `StacksFrontier.AlgebraicGeometry.Perfect.Coherator.QcqsQuasiCoherentDerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.preservesQuasicoherentOnCompactTarget` proves the proposition `AlgebraicGeometry.PreservesQuasicoherentOnCompactTarget`: for every quasi-compact quasi-separated morphism of schemes `f : X ⟶ S` whose target `S` is quasi-compact and quasi-separated, and every object `E` of `D(𝒪_X)` with quasi-coherent cohomology sheaves, the unbounded derived direct image `Rf_* E` (`RingedSpace.derivedPushforward`) has quasi-coherent cohomology sheaves.

For each degree the proof applies `AlgebraicGeometry.isQuasicoherent_homologyFunctor_derivedPushforward`, part (1) of Stacks Tag 08D5 for a quasi-compact quasi-separated morphism with quasi-compact target; the quasi-separatedness of `S` in the hypothesis is not used.

The module docstring names the unconditional consequence `AlgebraicGeometry.isQuasicoherent_derivedPushforward` for any quasi-compact quasi-separated `f`; it is proved in `StacksFrontier.AlgebraicGeometry.TotalDirectImage.QuasiCoherentDirectImage`, not here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Coherator/QcqsQuasiCoherentDerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
