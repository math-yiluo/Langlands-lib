# Testing support by annihilating sections

Module `StacksFrontier.AlgebraicGeometry.IdealPowerSmul.Support`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`closedIdeal Z` is the vanishing ideal sheaf `Scheme.IdealSheafData.vanishingIdeal Z` of a closed subset Z of X, the ideal of its reduced induced closed subscheme.

Let G be a submodule of a module F on X, with an explicit hypothesis that G is quasi-coherent, let U be an affine open and x ∈ U. `notMem_supp_of_smul_eq_zero`: if some r ∈ Γ(X, U) outside the prime ideal of x annihilates every section of G over U, then x is not in the support of G. By the affine support criterion, x lies in the support of G exactly when its prime lies in the support of the Γ(X, U)-module of sections of G over U; that would give a section killed by no element outside the prime, contradicting the choice of r.

The bound on the support of I₂ⁿ • F that the module docstring announces, and the lemmas leading to it, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealPowerSmul/Support.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IdealPowerSmul.exists_pow_mul_le_annihilator`, `Stacks.AlgebraicGeometry.IdealPowerSmul.exists_pow_mul_le_annihilator_of_isLocallyNoetherian`, `Stacks.AlgebraicGeometry.IdealPowerSmul.exists_supp_idealPowSmul_subset`, `Stacks.AlgebraicGeometry.IdealPowerSmul.exists_uniform_pow_mul_le_annihilator`, `Stacks.AlgebraicGeometry.IdealPowerSmul.fromSpec_mem`, `Stacks.AlgebraicGeometry.IdealPowerSmul.mem_closed_iff_vanishingIdeal_le`, `Stacks.AlgebraicGeometry.IdealPowerSmul.primeIdealOf_fromSpec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
