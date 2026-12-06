# Quotients by ideal powers and pullback to the corresponding subscheme

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientComparison.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an adjunction `L ⊣ R`, `isIso_map_of_unit_fac` gives invertibility of `L(q)` when the unit factors through an epimorphism q. The adjunct of the factoring map retracts `L(q)`, which is still epic.

For ideal-sheaf data I on X, let `ι` be the inclusion of the subscheme defined by `I^n`. `pushforward_smul_eq_zero` shows that functions killed by a comorphism annihilate pushforward sections. On affines `idealPower_smul_pushforward_eq_bot` applies this to `I(U)^n` and pushforwards along `ι`. Consequently any map `F → ι_*M` kills `I^nF` (`idealPowerMultiple_ι_comp_eq_zero`).

The quotient projection `F → F/I^nF` is an epimorphism (`epi_cokernel_π_idealPowerMultiple`). Factoring the unit through it gives `quotientSubschemeComparisonMap` from `F/I^nF` to `ι_*ι^*F`, normalized by `quotientSubschemeComparisonMap_π`. The adjunction lemma makes the pulled-back quotient projection an isomorphism (`isIso_pullback_map_cokernel_π`). `pullback_map_idealPowerMultiple_ι_eq_zero` cancels this isomorphism from the cokernel identity to show that the pullback of `I^nF → F` is zero. This does not assert that the comparison before pullback is an isomorphism. The uniqueness of the comparison and the data of a normalized isomorphism, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/QuotientComparison/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 9 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
