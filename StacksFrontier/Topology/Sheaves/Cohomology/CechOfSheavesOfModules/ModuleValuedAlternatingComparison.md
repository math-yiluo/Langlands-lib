# The alternating Čech complex computes module-valued Čech cohomology as a module

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, I a sheaf of R-modules and (U_i)_{i∈ι} a family of opens with union an open V (`hU`), where ι lies in the universe uM of the modules. The Čech cohomology of I for the cover is the homology of the slice model `cechComplex V U hU I`, a complex of R(V)-modules. The file shows that, for linearly ordered ι, the alternating Čech complex `alternatingModuleComplex` and the ordered one `orderedModuleComplex` compute it as R(V)-modules, not only as abelian groups.

## The slice model is the explicit complex

- `mcomp_smul` and `toCochainFun_smul`: taking the component at a tuple, and the family of all components, of a cochain of the slice model is R(V)-linear for the module structures `sectionsModuleOfLE` and `cochainModule`.
- `toCochainMod n` is this map as a morphism of R(V)-modules from the degree-n term of the slice model to `cechCochainModuleObj V U hU I n`; it is an isomorphism (`isIso_toCochainMod`) and commutes with the differentials (`toCochainMod_comm`).
- `cechComplexModuleIso` is the resulting isomorphism of complexes of R(V)-modules from `cechComplex V U hU I` to `cechModuleComplex V U hU I`, with components `toCochainMod` (`cechComplexModuleIso_hom_f`).
- `alternatingInclusionToCechComplex` is `alternatingModuleInclusion` followed by the inverse of this isomorphism: Tag 01FH for the slice model.

## Forgetting the module structures

`cechModuleComplexForget` and `alternatingModuleComplexForget` identify the images of `cechModuleComplex` and `alternatingModuleComplex` under `forget₂ (ModuleCat R(V)) AddCommGrpCat` with `Stacks.Cech.cechComplex U (abSections I)` and `Stacks.Cech.alternatingCechComplex U (abSections I)`, by identities in each degree. By `alternatingModuleInclusion_forget`, under these identifications the image of `alternatingModuleInclusion` is `Stacks.Cech.alternatingCechInclusion`.

## Cohomology

Let ι be linearly ordered.

- `isIso_homologyMap_map_alternatingModuleInclusion` and the instance `quasiIsoAt_map_alternatingModuleInclusion`: the image of the inclusion under the forgetful functor induces isomorphisms on homology in every degree, by the homotopy equivalence `Stacks.Cech.alternatingCechInclusion_homotopyEquivalence` (Tag 01FM).
- `quasiIsoAt_alternatingModuleInclusion` (Tag 01FM, R(V)-linearly): `alternatingModuleInclusion` is a quasi-isomorphism in every degree, since the forgetful functor preserves homology and reflects isomorphisms (`HomologicalComplex.quasiIsoAt_map_iff_of_preservesHomology`); `quasiIsoAt_alternatingInclusionToCechComplex` is the same for `alternatingInclusionToCechComplex`.
- `alternatingCechHomologyModuleIso p` is the isomorphism of R(V)-modules from the degree-p homology of the alternating complex to that of `cechComplex V U hU I` induced by `alternatingInclusionToCechComplex`; its docstring presents it as input to the comparison of Tag 01XD.
- `orderedCechHomologyModuleIso p` is the same for the ordered complex (Tag 01FI), through `orderedIsoAlternatingModuleComplex` (Tag 01FJ).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/ModuleValuedAlternatingComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechSheaf.toCochainMod_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
