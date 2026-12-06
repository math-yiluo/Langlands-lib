# Semilinear comparison of stalks and localizations

Module `StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSemilinearLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine neighborhood U of x, the structure stalk is isomorphic to the localization of Γ(X, U) at the corresponding prime (`stalkRingEquiv`, which carries germs of sections to their images, `stalkRingEquiv_algebraMap`). The stalk of a quasi-coherent F is likewise the localization of Γ(F, U), by a Γ(X, U)-linear equivalence (`stalkLinearEquiv`). `stalkLinearEquiv_smul` shows this equivalence is compatible with multiplication by all scalars in the stalk ring, via the ring equivalence, not just the scalars from Γ(X, U); the proof writes a scalar as r/s and cancels the germ of s.

If the localized module is maximal Cohen–Macaulay over the localized ring, the stalk is maximal Cohen–Macaulay over `𝒪_{X,x}` (`isMaximalCohenMacaulay_stalk`). Under the same hypothesis, `min_supportDim_le_depth_stalk` bounds min(k, dim Supp F_x) by the depth of F_x at the maximal ideal, for every natural number k.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/Points/StalkSemilinearLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
