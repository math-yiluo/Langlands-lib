# Comparing two realizations of the internal Hom complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.RealizationComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), all in one universe u, and let K, I be cochain complexes of 𝒪_X-modules. A realization `H : SheafHomComplex Rc K I` of SheafHom^•(K, I) is a complex `H.obj` of 𝒪_X-modules with, for every open U, an isomorphism of complexes of abelian groups `H.sectionsIso U` from Γ(U, `H.obj`) to the Hom complex Hom^•(K|_U, I|_U), compatible with restriction to smaller opens and with the action of 𝒪_X(U). Here K|_U is the restriction to the slice site over U (`restrictComplex`).

## Main definitions and results

- `localCochain` is the Hom cochain that a realization attaches to a section; `localCochain_d` says the differential of `H.obj` goes to the differential δ of the Hom complex, and `hom_ext` that a morphism into a degree of `H.obj` is determined by the local cochains of its values. `applyOver` evaluates a local cochain on a section of K over an open V ≤ U.
- For two realizations H, H', `compareFun` sends a section over U to the section of H' with the same local cochain (`localCochain_compareFun`). It is additive, 𝒪_X-linear and compatible with restriction (`compareFun_add`, `compareFun_smul`, `compareFun_restrict`), giving the morphism of 𝒪_X-modules `compareHom` in each degree, with `compareHom_self` (identity) and `compareHom_comp` (composition), and the morphism of complexes `compareComplexHom`.
- `isoOfRealizations` is the isomorphism `H.obj ≅ H'.obj` with inverse the comparison in the other direction. `isoOfRealizations_sectionsIso` says that applying it and then the identification of H' gives the identification of H on sections over U; with `hom_ext` this formula determines the isomorphism.

Everything is checked on sections: 𝒪_X-linearity and compatibility with restriction come from the two compatibility fields of the realizations, and commutation with differentials from `localCochain_d`.

## Watch for

The module docstring also announces that the isomorphism is the map induced by the identities of K and I and the only such map, and that these isomorphisms are reflexive and transitive; none of these statements is in the file. The file cites Tags 0A8S and 0A8L.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/RealizationComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 19 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.compareHom_app`, `Stacks.SheafOfModules.eq_of_isInducedMap_id`, `Stacks.SheafOfModules.induced_map_ext`, `Stacks.SheafOfModules.isoOfRealizations_isInducedMap`, `Stacks.SheafOfModules.isoOfRealizations_refl`, `Stacks.SheafOfModules.isoOfRealizations_trans`, `Stacks.SheafOfModules.over_id`, `Stacks.SheafOfModules.over_id_comp_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
