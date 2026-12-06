# Artin–Rees separation by an ideal power

Module `StacksFrontier.AlgebraicGeometry.Cohomology.CoherentExtension.ArtinReesSeparation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be coherent on a Noetherian scheme `X`, `G : F.Submodule` quasi-coherent, and `I` a quasi-coherent ideal sheaf, given as a submodule of the unit module. Suppose `I(U)ⁿ • G(U) = ⊥` for all affine opens `U` and one fixed exponent `n`. Then `exists_idealPow_smul_inf_eq_bot` gives a uniform `m` such that `I(U)ᵐ • Γ(F, U) ⊓ G(U) = ⊥` on every affine open.

Indeed the sheaf Artin–Rees lemma `exists_ideal_pow_smul_inf_eq` (Tag 01YA) gives a single `c` and expresses the intersection at `m = n + c` as the `I(U)ⁿ`-multiple of the intersection at `c`, which lies in `I(U)ⁿ • G(U)`. This is the separation step used in Tag 01YB, not the morphism-extension statement itself.

The module docstring also announces monotonicity of the ideal-power annihilator subsheaves and two specializations to them (Tag 01PQ); they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/ArtinReesSeparation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_idealPow_smul_inf_idealPowerAnnihilator_eq_bot`, `AlgebraicGeometry.exists_idealPow_smul_inf_idealPowerAnnihilator_eq_bot_of_stabilizes`, `AlgebraicGeometry.idealPow_smul_idealPowerAnnihilator_eq_bot`, `AlgebraicGeometry.idealPowerAnnihilator_monotone`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
