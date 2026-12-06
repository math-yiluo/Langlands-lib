# Module stalks and their maximal-ideal submodules

Module `StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `𝒪_X`-module `M` on a scheme `X` and `x ∈ X`, `stalkModule` gives the `𝒪_{X,x}`-module structure on the stalk `M_x`; it is a scoped instance, available after opening `Stacks.ModuleStalk`. `germ_smul` and `Γgerm_smul` say that the germ of `a • t` is the germ of `a` times the germ of `t`. A morphism `φ : M ⟶ N` induces the function `mapFun` and the `𝒪_{X,x}`-linear map `map`, whose value on a germ is the germ of `φ` applied to the same local section (`mapFun_germ`). Linearity is checked after restricting representatives to a common neighbourhood, while composition and identity are checked on representatives; an isomorphism induces the linear equivalence `equivOfIso`.

The submodule `maximalSmul` is `𝔪_x M_x`. The lemma `smul_mem_maximalSmul_iff` says that `r • m` lies in it exactly when `r` is a nonunit or `m` already lies in it: a nonunit belongs to `𝔪_x`, whereas a unit can be inverted. By `maximalSmul_map` and `mem_maximalSmul_mapFun_iff`, the stalk equivalence of an isomorphism `M ≅ N` carries `𝔪_x M_x` onto `𝔪_x N_x`. No invertibility assumption on `M` is used.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePowers/ModuleStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
