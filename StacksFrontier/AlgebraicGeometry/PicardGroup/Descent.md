# Trivializing module sheaves by a global section

Module `StacksFrontier.AlgebraicGeometry.PicardGroup.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site, `bijective_unitHomEquiv_symm_val_app_iff` says that the component at an object of the module map `𝒪 → L` given by a global section s is bijective exactly when multiplication by the value of s there is; the two maps agree by definition. On a ringed space, `bijective_app_of_bijective_on_cover` says that a module map bijective on every open contained in a member of an open cover is bijective on every open. Those smaller opens form a basis, so the isomorphism criterion for sheaves applies.

If multiplication by s meets that condition, `nonempty_iso_unit_of_bijective_smul_on_cover` obtains `L ≅ 𝒪` from the resulting isomorphism. The hypothesis is on all subopens of the covering members, not merely on their global sections. `map_restrict_comp` gives the two-step restriction identity by functoriality. The module docstring announces the descent of triviality of the Picard group (Tag 0BDA) along isomorphisms, two-open covers and opens over which functions extend, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardGroup/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 4 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
