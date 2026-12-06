# Detecting annihilation by an ideal-sheaf power on affine opens

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.PowerAnnihilated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme, I a quasi-coherent ideal sheaf on X given by its affine-local ideal data, and M a sheaf of 𝒪_X-modules. The subsheaf IⁿM is `idealPowerMultiple I n M`. This file shows that IⁿM is zero exactly when, on every affine open U, the ideal I(U)ⁿ kills every section of M over U.

- `ideal_smul_top_eq_bot_iff`: for an ideal J of a commutative ring R and an R-module N, J • ⊤ = ⊥ if and only if r • x = 0 for all r ∈ J and x ∈ N.
- `bot_submodule_obj_eq_bot`: the zero subsheaf of M has zero sections over every open.
- `idealPowerMultiple_eq_bot_iff_affine_smul_top`: IⁿM = 0 if and only if I(U)ⁿ • Γ(U, M) = 0 for every affine open U.
- `idealPowerMultiple_eq_bot_iff_affine_sections_annihilated`: the same in elementwise form, r • x = 0 for every affine open U, every r ∈ I(U)ⁿ and every x ∈ Γ(U, M).
- `affine_sections_annihilated_of_idealPowerMultiple_eq_bot`: the forward direction of the elementwise form.

The proof tests the affine-local universal property of IⁿM (`idealPowerMultiple_le_iff`) against the zero subsheaf, whose sections vanish, and then uses the annihilator criterion for an ordinary module. No quasi-coherence of M is needed.

The predicates on sheaves, inverse systems and morphisms of inverse systems announced in the module docstring, and the results about them and about locality on the base, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/PowerAnnihilated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 5 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
