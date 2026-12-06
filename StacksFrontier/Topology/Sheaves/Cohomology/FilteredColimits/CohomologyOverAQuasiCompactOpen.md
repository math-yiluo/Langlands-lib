# Cohomology over a quasi-compact open commutes with filtered colimits

Module `StacksFrontier.Topology.Sheaves.Cohomology.FilteredColimits.CohomologyOverAQuasiCompactOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : Type u` be a topological space whose quasi-compact opens form a basis (`hBasis : PrespectralSpace X`) and in which two quasi-compact opens have quasi-compact intersection (`hInter : QuasiSeparatedSpace X`). Let `R` be a `RingCat.{u}`-valued sheaf of rings on X, U a quasi-compact open and I a small filtered category in `Type u`. Hᑫ(U, −) is `Hfunctor R U q`, the right derived functor of sections over U on sheaves of 𝒪_X-modules, valued in abelian groups.

## Main results

`isIso_colimit_post_Hfunctor_of_isCompact` (Tag 01FF): for every F : I ⥤ Mod(𝒪_X) and every q : ℕ the canonical map colimᵢ Hᑫ(U, Fᵢ) → Hᑫ(U, colimᵢ Fᵢ), `colimit.post F (Hfunctor R U q)`, is an isomorphism. No typeclass hypothesis is assumed: sheafification, `WEqualsLocallyBijective` and enough injectives in `SheafOfModules.{u} R` are found as instances.

The proof feeds two inputs to the induction on q, `Colimit.isIso_colimit_post_Hfunctor_of_preservesColimitsOfShape`: the degree-zero statement `Sections.preservesColimitsOfShape_secF_of_isCompact` (Tag 009F for modules), and `isZero_Hfunctor_succ_obj_colimit_of_injective`, which says Hⁿ⁺¹(U, colimᵢ Eᵢ) = 0 for every n and every system E : I ⥤ Mod(𝒪_X) of injective modules.

## The vanishing

The vanishing is Tag 01EW (`BasisCycles.isZero_hgroup_of_cech_isZero_on_basis`) applied to the basis of all quasi-compact opens (`isBasis_compactOpens`) and to `compactCovers X`, the finite open covers of a quasi-compact open by quasi-compact opens. The steps:

- `isCompact_coe_finsetInf`, `isCompact_coe_iInf`: a nonempty finite intersection of quasi-compact opens is quasi-compact (only `hInter` is used);
- `compactCovers_mem_compactOpens`: for a cover in `compactCovers X`, the covered open, the members and all intersections in its Čech complex are quasi-compact;
- `exists_compactCover_refines`: every open cover of U is refined by a cover of U in `compactCovers X` (Tag 0069);
- `preservesColimitsOfShape_piEval_comp`: for a finite family V of quasi-compact opens, F ↦ ∏ₜ Γ(V t, F) on sheaves of modules preserves colimits of shape I, since each factor does (Tag 009F) and a finite product of abelian groups is a coproduct;
- `preservesColimitsOfShape_cechComplexFunctor_comp`: for W in `compactCovers X`, sending a sheaf of modules to the Čech complex for W of its underlying abelian presheaf preserves colimits of shape I;
- `cechCohomologyIsZero_colimit`: for E as above and W in `compactCovers X`, the Čech cohomology of colimᵢ Eᵢ for W vanishes in positive degrees. Each injective Eᵢ is flasque, so its Čech complex is acyclic in positive degrees, and a filtered colimit of such complexes stays acyclic there (Tags 01EP, 09SZ, 00DB).

## Watch for

All universes are equal. The Stacks statement uses directed systems; the file allows any small filtered category. The two conditions on X are explicit arguments, not instances.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01FF](https://stacks.math.columbia.edu/tag/01FF) | `isIso_colimit_post_Hfunctor_of_isCompact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/CohomologyOverAQuasiCompactOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
