# Stalks of the structure sheaf and the global generator one

Module `StacksFrontier.AlgebraicGeometry.AmpleWire.UnitStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, `unitModule X` denotes `𝒪_X` as a module over itself. `unitStalkIso` identifies its stalk at `x`, taken in `Ab`, with the underlying abelian group of `𝒪_{X,x}`: forgetting from commutative rings to abelian groups preserves the filtered neighbourhood colimit. The underlying map `unitStalkFun` sends section germs to their ring-valued germs (`unitStalkFun_germ`, `unitStalkFun_Γgerm`). It is additive, and `unitStalkFun_smul` turns the stalk action into multiplication by reducing both terms to representatives on a common neighbourhood.

`mem_maximalIdeal_of_mem_maximalSmul` carries the maximal-ideal multiple of the module stalk into `𝔪_x`, by additivity and scalar compatibility. Consequently `Γgerm_notMem_maximalSmul_of_eq_one` shows that the germ at `x` of a global section `t` with `1 = t` does not lie in `𝔪_x · (𝒪_X)_x`, since `1` is a unit of `𝒪_{X,x}`. Since multiplying that section by a global section `r` gives `r` (`smul_unitModule_one`), `unitBasis` makes `1` a `NonvanishingBasis` of `𝒪_X`: it vanishes nowhere and its multiples are all global sections. This comparison is for the structure sheaf, not an identification of general module stalks with ring stalks. The module docstring also announces the comparison as an `𝒪_{X,x}`-linear equivalence, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleWire/UnitStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 13 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Ample.smul_eq_mul_unitModule`, `Stacks.Ample.unitStalkEquiv`, `Stacks.Ample.unitStalkEquiv_apply`, `Stacks.Ample.unitStalkFun_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
