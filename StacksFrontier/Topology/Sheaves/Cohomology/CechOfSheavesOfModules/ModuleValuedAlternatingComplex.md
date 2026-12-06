# Explicit Čech complexes of a sheaf of modules over the ring of sections

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, I a sheaf of R-modules and (U_i)_{i∈ι} a family of opens with union an open V (`hU`), where ι lies in the universe of the modules. Every intersection U_{i_0} ∩ … ∩ U_{i_p} is contained in V (`cechInter_le_covered`), so its sections form an R(V)-module, and the explicit Čech cochains `CechCochains.Cochain U (abSections I) p` become R(V)-modules with R(V)-linear differentials. The module structures are definitions, not instances, as they depend on `hU` and on containments of opens.

## Module structures

- `sectionsModuleOfLE V I h`, for h : W ≤ V, is the R(V)-module structure on the sections of I over W that `sectionsPresheaf V I` carries at `Over.mk (homOfLE h)`.
- `res_smul`, `restr_smul` and `map_smul_of_le`: for opens W ≤ W' contained in V, restriction from W' to W is R(V)-linear, whether written with `res`, with `CechCochains.restr` or along a morphism of opens.
- `cochainModule p` makes the degree-p cochains an R(V)-module tuplewise (`cochain_smul_apply`). `permIso_smul`: the identification of sections along a permutation of a tuple is linear. `cechD_smul`: the Čech differential is linear.
- `alternatingSubmodule p` is the submodule of alternating cochains; its carrier is that of `CechCochains.alternatingSubgroup`.

## The usual and the alternating complex

`cechCochainModuleObj`, `alternatingCochainModuleObj`, `cechDLinear`, `alternatingDLinear`, `cechModuleDiff`, `alternatingModuleDiff` and `alternatingModuleSubtype` are the terms, the differentials and the degreewise inclusion as R(V)-modules and linear maps; by `cechModuleDiff_comp` and `alternatingModuleDiff_comp` consecutive differentials compose to zero. `cechModuleComplex` and `alternatingModuleComplex` (the latter Tag 01FH) are the resulting complexes of R(V)-modules indexed by ℕ, and `alternatingModuleInclusion` (Tag 01FH) includes the second in the first. The simp lemmas `cechModuleComplex_X`, `cechModuleComplex_d`, `alternatingModuleComplex_X`, `alternatingModuleComplex_d` and `alternatingModuleInclusion_f` unfold them.

## The ordered complex

Let ι be linearly ordered. `ordCochainModule` and `ordCochain_smul_apply` make the ordered cochains, indexed by strictly increasing tuples, an R(V)-module, and `ordD_smul`, `ordDLinear`, `ordCochainModuleObj`, `ordModuleDiff` and `ordModuleDiff_comp` give `orderedModuleComplex` (Tag 01FI), unfolded by `orderedModuleComplex_X` and `orderedModuleComplex_d`.

- `CechCochains.pi_cechD_of_isAlternating`: for a presheaf of abelian groups G on a space, a family of opens with linearly ordered index type and an alternating cochain t, restricting d t to the strictly increasing tuples gives the ordered differential of the restriction of t.
- `piLinear` restricts an alternating cochain to the strictly increasing tuples; it is bijective by `piLinear_bijective` (Tag 01FJ), and `cLinearEquiv` is the resulting linear isomorphism.
- `alternatingIsoOrderedModuleComplex` and its inverse `orderedIsoAlternatingModuleComplex` (Tag 01FJ) are isomorphisms of complexes of R(V)-modules between the alternating and the ordered complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/ModuleValuedAlternatingComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
