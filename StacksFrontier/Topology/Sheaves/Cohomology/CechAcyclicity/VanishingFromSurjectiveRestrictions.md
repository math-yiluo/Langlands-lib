# Čech vanishing from surjective restrictions

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.VanishingFromSurjectiveRestrictions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space (`TopCat.{u}`), (U_i)_{i ∈ ι} a family of opens with ι : Type v, and F a sheaf of abelian groups on X with values in `AddCommGrpCat.{v}`, the universe of the index type. `isZero_cechCohomology_of_surjective_restrictions` takes an open U₀ with U₀ = ⋃ U_i and assumes that F(U₀) → F(V) is surjective for every V ⊆ U₀ that is the union, over a set of nonempty finite subsets s of ι, of the intersections ⋂_{i∈s} U_i. It concludes that the homology of Mathlib's Čech complex `cechComplexFunctor U` of F is zero in every degree p > 0. This is Tag 0A36.

## Definitions and lemmas

`interF U s` is the intersection ⋂_{i∈s} U_i for a finite subset s, with `interF_eq_biInf`, `interF_union`, `interF_singleton`, and `exists_interF_eq_inter` (each intersection U_{i₀} ∩ … ∩ U_{iₚ} of the Čech complex is some `interF U s` with s nonempty). `IsUnionInter U V` says that V is a union of such intersections over nonempty s; `isUnionInter_exists_subtype` rewrites it in the indexed form used by the hypothesis above. The class contains every such intersection (`isUnionInter_interF`, `isUnionInter_inter`), each U_a (`isUnionInter_single`), the union of the family and of any subfamily (`isUnionInter_iSup`, `isUnionInter_part`), and is closed under binary meets (`isUnionInter_inf`, `isUnionInter_inf_right`). `inter_inf_inf_iSup` and `iSup_inter_single_inf` are two identities of opens used in the proof.

## Proof

`exists_res_eq_of_surjective` turns the hypothesis into an extension property: a section over a union of finite intersections W′ extends to every open W with W′ ⊆ W ⊆ ⋃ U_i. The main theorem feeds this to the vanishing theorem for relative Čech complexes, `FlasqueCech.vanishing`, for the class of opens Z such that Z ∩ ⋃ U_i is a union of finite intersections, applied at Z = X, and identifies the relative complex at the top open with the Čech complex of F by `shrinkTopIso`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A36](https://stacks.math.columbia.edu/tag/0A36) | `isZero_cechCohomology_of_surjective_restrictions` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/VanishingFromSurjectiveRestrictions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RaviCech.interF_le_iSup`, `Stacks.Cohomology.RaviCech.isUnionInter_le_iSup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
