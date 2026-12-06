# Restriction of monomial bases and symmetric powers of finite free modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerSheafify`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite index type `I`, the exponent vectors `d : I →₀ ℕ` of total degree `n` form a finite type (`Finsupp.instFiniteDegreeEq`). `Finsupp.exists_prod_fin_eq_prod` enumerates the multiset of indices of total degree `n` by `Fin n`, repeating each index according to its exponent. The enumeration is independent of the commutative monoid in which the product is formed. `SymPow.exists_prod_ι_eq_coe_basisSymmetricPower_uniform` specializes it to monomial basis vectors of symmetric powers, with the same enumeration for any ring, module and basis in the stated universe.

Let `O` be a presheaf of commutative rings with underlying ring presheaf a sheaf. For the free module sheaf on a finite `I` with decidable equality, `Stacks.SheafOfModules.freeCoordBasis_map` proves that restriction preserves its labelled basis vectors: the coordinates are Kronecker deltas, unchanged by ring restriction. `basisSymPowSections_map` proves the analogous identity for the degree-`n` monomial basis by expressing a basis vector on both objects by the same product. Thus `symPowFreeEquiv` matches basis vectors on sections and `symPowFreeIso` assembles those matches into an isomorphism from the presheaf symmetric power to the underlying presheaf of the free module sheaf on the degree-`n` exponent vectors.

The comparisons assume weak sheafification of abelian groups and the locally bijective description of weak equivalences, in the common ring and module universe. The isomorphism in this file is between presheaves of modules. The module docstring also announces the exterior-power analogues and the sheaf-level isomorphism Symⁿ(free I) ≅ free {d | deg d = n}; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreePowerSheafify.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 8 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.basisExtPowSections_map`, `Stacks.SheafOfModules.exists_finite_nonempty_iso_free_exteriorPower`, `Stacks.SheafOfModules.exists_finite_nonempty_iso_free_symmetricPower`, `Stacks.SheafOfModules.extPowFreeEquiv`, `Stacks.SheafOfModules.extPowFreeIso`, `Stacks.SheafOfModules.exteriorPowerFreeIso`, `Stacks.SheafOfModules.exteriorPowerFreeIsoOfIso`, `Stacks.SheafOfModules.symmetricPowerFreeIso`, `Stacks.SheafOfModules.symmetricPowerFreeIsoOfIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
