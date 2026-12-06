# Cochains of the slice Čech complex as families of sections

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.SliceSiteComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, I a sheaf of R-modules and (U_i)_{i∈ι} a family of opens with union an open V (`hU`), where ι lies in the universe uM of the modules. Two Čech complexes are compared. The slice model is `cechComplex V U hU I`, built in `Over V`. The explicit model of Tag 01FJ has as degree-n cochains `CechCochains.Cochain U (abSections I) n`, the families of sections of I over the intersections U_{x_0} ∩ … ∩ U_{x_n}, taken as infima, with differential `CechCochains.cechD`, the alternating sum of the face restrictions.

- `toCochainFun` sends a cochain s of degree n of the slice model to the family of its components `mcomp`, each restricted along `Stacks.Cech.cechComplexInter_eq`, the equality of the product `inter U x` of the selected opens with their infimum; `toCochainFun_apply` unfolds it.
- `toCochainFun_injective` and `toCochainFun_surjective`: in every degree this is a bijection, so a cochain of the slice model is exactly a family of sections over the intersections.
- `toCochainFun_md`: it carries the differential `md` of the slice model to `CechCochains.cechD`.
- `mcomp_add`: taking components is additive.
- `res_ge_res_le` and `res_le_res_ge`: for a presheaf of abelian groups on the opens of a space and an equality W = W', restricting along it and back is the identity.

The module docstring also announces the isomorphism of complexes of abelian groups built from these maps, the comparison with the alternating Čech complex and the consequences for Čech cohomology; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/SliceSiteComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 8 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
