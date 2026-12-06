# The internal Hom sheaf out of the structure sheaf

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.InternalHomSheafFromStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`) and G a sheaf of 𝒪_X-modules. The file proves Hom_{𝒪_X}(𝒪_X, G) ≅ G.

`unitOverAddEquiv Rc G U` identifies the morphisms 𝒪_U → G|_U of modules on the slice over an open U with G(U), as additive groups, by evaluation at the unit section. `unitOverAddEquiv_symm_app_one` and `unitOverAddEquiv_symm_app_one_top` say that the morphism attached to b ∈ G(U) sends 1 over V ⊆ U to b|_V, and over U to b; `unitOverAddEquiv_symm_restrict` and `unitOverAddEquiv_symm_smul` give its compatibility with restriction and with multiplication by sections of 𝒪_X, as equalities of morphisms.

`unitSheafHom` makes G itself a term of the structure `SheafHom` of Tag 01CO for the pair (𝒪_X, G). `internalHomSheafUnitIso` is the resulting isomorphism between the internal Hom sheaf `RingedSite.internalHomSheaf` of the site of opens from 𝒪_X to G and G, obtained by comparing two `SheafHom` data (`SheafHom.objIso`). The module docstring also announces the same isomorphism for any module isomorphic to 𝒪_X, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/InternalHomSheafFromStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.internalHomSheafIsoOfIsoUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
