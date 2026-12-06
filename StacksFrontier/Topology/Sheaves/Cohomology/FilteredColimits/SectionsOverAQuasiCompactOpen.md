# Sections over a quasi-compact open and filtered colimits

Module `StacksFrontier.Topology.Sheaves.Cohomology.FilteredColimits.SectionsOverAQuasiCompactOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : Type u` be a topological space whose quasi-compact opens form a basis (`PrespectralSpace X`) and in which the intersection of two quasi-compact opens is quasi-compact (`QuasiSeparatedSpace X`); both are explicit hypotheses `hBasis` and `hInter`. Let U be a quasi-compact open of X and I a small filtered category in `Type u`. The file shows that F ↦ F(U) preserves colimits of shape I, first for sheaves of sets, then of abelian groups, then of modules. This is Tag 009F, deduced from its version for sites, part (4) of Tag 0738.

## Main results

- `isQuasiCompactObject_of_isCompact`: a quasi-compact open is a quasi-compact object of the site of opens (Tag 090H): every covering is refined by a covering through finitely many of its members. No hypothesis on X.
- `exists_finite_quasiCompact_refinement`: under the two hypotheses, every covering sieve of U contains the sieve of a finite covering of U whose pairwise pullbacks (intersections) are quasi-compact objects. This is the hypothesis of part (4) of Tag 0738; it comes from `hasCofinalCompactRefinements_of_isCompact_isOpen` (Tag 0069).
- `preservesColimitsOfShape_sheafSections_type_of_isCompact`: Γ(U, −) on sheaves of sets in `Type u` preserves colimits of shape I, by part (4) of Tag 0738 (`CategoryTheory.Sheaf.injective_and_bijective_colimit_post_sheafSections`).
- `preservesColimitsOfShape_sheafSections_of_isCompact`: the same for sheaves of abelian groups, since the forgetful functor to sets reflects isomorphisms and preserves filtered colimits.
- `preservesColimitsOfShape_toSheaf`: for a `RingCat.{u}`-valued sheaf of rings `R`, the forgetful functor `SheafOfModules.toSheaf R` to abelian sheaves preserves colimits of every small shape in `Type u`, filtered or not. A sheaf of modules is the sheafification of its underlying presheaf of modules, and sheafification commutes with forgetting the module structure.
- `preservesColimitsOfShape_secF_of_isCompact`: Γ(U, −) = `secF R U` from `SheafOfModules.{u} R` to abelian groups preserves colimits of shape I, as the composite of the two previous functors.

Two general lemmas do the changes of coefficients. `preservesColimit_of_leftAdjointFactorisation`: if L : A ⥤ B and L ⋙ G preserve colimits of shape I, A has them and D ≅ P ⋙ L, then G preserves the colimit of D. `preservesColimitsOfShape_sheafCompose`: on a small site where A and B have sheafification and colimits of shape I, if F : A ⥤ B preserves sheafification and colimits of shape I, then post-composition `sheafCompose J F` on sheaves preserves colimits of shape I.

## Watch for

All universes are equal. Despite its name, `preservesColimit_of_leftAdjointFactorisation` only asks that L preserve colimits of shape I. The results for abelian groups and modules assume sheafification of abelian presheaves on X, and those for modules also `WEqualsLocallyBijective`. The conclusions are `PreservesColimitsOfShape`; since the colimits exist, this says that the canonical map colimᵢ Fᵢ(U) → (colimᵢ Fᵢ)(U) is an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/SectionsOverAQuasiCompactOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
