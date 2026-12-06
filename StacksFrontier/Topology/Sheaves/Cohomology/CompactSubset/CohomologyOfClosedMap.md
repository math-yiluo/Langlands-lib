# Cohomology near a subset compared with cohomology of the restriction

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.CohomologyOfClosedMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in universe u, Z ⊆ X any subset with the subspace topology, and F a sheaf of abelian groups on X. The file builds the comparison map of Tag 09V3

colim_{U ⊇ Z open} Hᵖ(U, F) → Hᵖ(Z, F|_Z),

where Hᵖ(U, F) is Mathlib's `cohomologyPresheaf`, the group Extᵖ(ℤ_U, F) out of the free abelian sheaf ℤ_U on U. The cohomology part assumes `HasExt.{u}` for abelian sheaves on X and on Z.

## Main definitions and results

- `restrictionFunctor X Z`: the inverse image of abelian sheaves along the inclusion of Z; it is additive and preserves finite limits and finite colimits.
- `freeRestrictionMap Z U`: for an open U ⊇ Z, the map ℤ_Z → (ℤ_U)|_Z corresponding to the section of (ℤ_U)|_Z over Z induced by the generator of ℤ_U (`sectionsEquiv_freeRestrictionMap`); `freeRestrictionMap_comp` shows compatibility with shrinking U.
- `openNeighborhoodCohomology Z F p`: the diagram U ↦ Hᵖ(U, F) over the open neighbourhoods of Z.
- `cohomologyOfClosedMapComp Z F p U`: Hᵖ(U, F) → Hᵖ(Z, F|_Z), restriction of an Ext class along the exact functor `restrictionFunctor X Z` followed by precomposition with `freeRestrictionMap`. By `cohomologyOfClosedMapComp_naturality` these maps form a cocone.
- `cohomologyOfClosedMap Z F p`: the induced map out of the colimit; `cohomologyOfClosedMap_ι` computes it on the class of a neighbourhood, and `exists_colimit_ι_openNeighborhoodCohomology` shows that every element of the colimit is such a class.
- In degree 0, `cohomologyOfClosedMapComp_zero_apply`, `openNeighborhoodCohomologyZeroIso` and `extSectionsAddEquiv_cohomologyOfClosedMap_zero` identify the map, after identifying H⁰ with sections, with the comparison `subsetSectionsMap F Z` of sections.
- `cohomologyOfClosedMap_ι_comp`: the comparison is compatible with composition by a class β ∈ Extᵐ(F, G), restricted to Z on the target side.
- `ambientSection_naturality` and `ambientSection_naturality_apply`: for a continuous map f : X → Y and sheaves with values in a concrete category with limits and colimits whose forgetful functor preserves limits and filtered colimits and reflects isomorphisms, the section of f⁻¹F induced by a section of F is natural in F. This gives the compatibilities of `freeRestrictionMap` and the degree-zero computation.

## Watch for

No hypothesis on Z is made here; despite its name, `cohomologyOfClosedMap` does not involve a closed map. The module docstring also announces that the map is an isomorphism in degree zero for quasi-compact Z whose distinct points have disjoint neighbourhoods, and a vanishing of Ext groups into restrictions of injective sheaves; the file proves neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/CohomologyOfClosedMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Topology.ext_eq_zero_of_injective_restriction`, `Stacks.Topology.isIso_cohomologyOfClosedMap_zero`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
