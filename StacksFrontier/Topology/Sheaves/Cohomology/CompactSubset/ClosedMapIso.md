# Injectivity of the neighbourhood comparison by dimension shifting

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.ClosedMapIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in universe u, Z ⊆ X a subset, and assume `HasExt.{u}` for abelian sheaves on X and on Z. The file works with the comparison map `cohomologyOfClosedMap Z F p : colim_{U ⊇ Z open} Hᵖ(U, F) → Hᵖ(Z, F|_Z)` of Tag 09V3, with cohomology written as Ext groups out of the free abelian sheaves ℤ_U (`freeNhdsMap` is the map ℤ_V → ℤ_U for open neighbourhoods V ⊆ U).

## Main results

- `injective_cohomologyOfClosedMap_succ`: suppose the comparison map in degree p is bijective for every abelian sheaf on X, and let 0 → F₁ → F₂ → F₃ → 0 be a short exact sequence of abelian sheaves with F₂ injective. Then the comparison map in degree p + 1 is injective for F₁.
- `exists_colimit_ι_ext`, `exists_map_eq_of_colimit_ι_eq`, `exists_comp_eq_of_colimit_ι_eq`, `colimit_ι_eq_zero_of_map_eq_zero` and `colimit_ι_eq_zero_of_comp_eq_zero`: the filtered colimit over the neighbourhoods on elements. Every element is the class of an Ext class on some neighbourhood, two classes with equal images agree on a smaller neighbourhood, and a class vanishing on a smaller neighbourhood is zero.

The proof of injectivity: a class x ∈ Extᵖ⁺¹(ℤ_U, F₁) dies in Extᵖ⁺¹(ℤ_U, F₂) because F₂ is injective, so it is the connecting image of some b ∈ Extᵖ(ℤ_U, F₃). If its image on Z vanishes, the image of b on Z lifts to Hᵖ(Z, F₂|_Z); bijectivity in degree p for F₂ and F₃ shows that b comes from F₂ on a smaller neighbourhood, where x then vanishes.

## Watch for

The result neither assumes nor uses that Z is quasi-compact or that its points are separated. The module docstring announces surjectivity in degree p + 1 and that the comparison is an isomorphism in every degree for quasi-compact Z whose distinct points have disjoint open neighbourhoods in X; the file proves neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ClosedMapIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 8 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Topology.bijective_cohomologyOfClosedMap`, `Stacks.Topology.isIso_cohomologyOfClosedMap`, `Stacks.Topology.openNeighborhoodCohomology_map_apply`, `Stacks.Topology.surjective_cohomologyOfClosedMap_succ`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
