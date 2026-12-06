# Coherence of ideal-power subsheaves

Module `StacksFrontier.AlgebraicGeometry.IdealPowerSmul.Coherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.IdealPowerSmul.isFiniteType_of_finite_sections` proves that a quasi-coherent module with finite sections over each affine open is of finite type. On the cover of X by all its affine opens its sections yield finite modules presenting the sheaf there.

On a locally Noetherian scheme X, `isCoherent_of_isQuasicoherent_submodule` proves that a submodule G of a coherent module F, given with an explicit hypothesis that G is quasi-coherent, is coherent: on each affine open its sections form a submodule of a finite module over a Noetherian ring. Finite type then follows from the affine test, and together with quasi-coherence implies coherence. In particular `isCoherent_idealPowSmul` proves coherence of `idealPowSmul I n F`, the submodule Iⁿ • F, for every n and for a quasi-coherent sheaf of ideals I : `X.IdealSheafData`, its quasi-coherence coming from `isQuasicoherent_idealPowSmul` (another file); quasi-coherence and coherence of F are instance arguments. No quasi-compactness of X is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealPowerSmul/Coherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
