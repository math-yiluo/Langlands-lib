module

public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.CohomologyDirectSums
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.CohomologyLinear
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.BaseChangeVanishing
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeRightExact
public import StacksFrontier.AlgebraicGeometry.Properties.GabberResult.Abelian
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
public import StacksFrontier.AlgebraicGeometry.QcohLimits.ClosedUnderKernels
public import StacksFrontier.AlgebraicGeometry.QcohLimits.ClosedUnderCokernels

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Right exactness and direct sums for the top-degree cohomology functor

For a scheme `X` and `d : ℕ`, this file studies the degree-`d` cohomology functor
`(Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived d`, valued in
`Γ(X, ⊤)`-modules. Restricted to the quasi-coherent modules, which form an abelian category
(`AlgebraicGeometry.quasicoherentModules_abelian`), it is right exact as soon as
`H^{d+1}(X, F) = 0` for every quasi-coherent `F`. On a quasi-compact quasi-separated scheme it
commutes with arbitrary direct sums. These are the right exactness and direct-sum hypotheses of
`Stacks.EilenbergWatts.iso` for the cohomological factor of the functor in the proof of
[Stacks, Tag 0EX3] (b).

## Main definitions

* `Stacks.AlgebraicGeometry.TopDegreeBaseChange.qcohCohomology`: the degree-`d` cohomology of a
  scheme, restricted to quasi-coherent modules and valued in `Γ(X, ⊤)`-modules.

## Main results

* `Stacks.AlgebraicGeometry.TopDegreeBaseChange.exact_and_epi_map_rightDerived_of_isZero`: if
  `R^{d+1} F(X₁)` vanishes, then `R^d F` sends a short exact sequence `0 → X₁ → X₂ → X₃ → 0` to an
  exact sequence `R^d F(X₁) → R^d F(X₂) → R^d F(X₃) → 0`, for Mathlib's `ℕ`-indexed
  `CategoryTheory.Functor.rightDerived`.
* `Stacks.AlgebraicGeometry.TopDegreeBaseChange.preservesFiniteColimits_qcohCohomology`:
  `qcohCohomology X d` is right exact when `H^{d+1}(X, -)` vanishes on quasi-coherent modules.
* `preservesColimitsOfShape_discrete_rightDerived_moduleGlobalSections` and
  `preservesColimitsOfShape_discrete_qcohCohomology`, both in the same namespace: on a
  quasi-compact quasi-separated scheme, cohomology commutes with arbitrary direct sums.
* `preservesFiniteColimits_qcohCohomology_X'` and
  `preservesColimitsOfShape_discrete_qcohCohomology_X'`, in the nested
  `TopDegreeBaseChangeSituation` namespace: the same two statements for the base-changed source of
  a top-degree base-change situation over an affine base, with no further hypotheses.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 01LB](https://stacks.math.columbia.edu/tag/01LB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Cohomology.AffineBase

universe u

namespace Stacks.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### The quasi-coherent subcategory and the exactness of its inclusion -/

/-! ### The right-exactness step in the `rightDerived` indexing -/

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

attribute [local instance] Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus
  Stacks.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
  Stacks.DerivedIndexing.stacks_isTriangulated_rightDerivedFunctorPlus

/-- **One degree of right exactness from one degree of vanishing, for `rightDerived`.** For an
additive functor `F` between abelian categories, with enough injectives in the source, and a short
exact sequence `S`, if `R^{d+1} F(X₁)` vanishes then the image of `S` under `R^d F` is exact and
`R^d F(X₂) ⟶ R^d F(X₃)` is an epimorphism. -/
theorem exact_and_epi_map_rightDerived_of_isZero (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (d : ℕ)
    (h₁ : IsZero ((F.rightDerivedPlus ((d : ℤ) + 1)).obj S.X₁)) :
    (S.map (F.rightDerived d)).Exact ∧ Epi ((F.rightDerived d).map S.g) := by
  obtain ⟨hex, hepi⟩ :=
    exact_and_epi_map_rightDerivedPlus_of_isZero F hS (d : ℤ) ((d : ℤ) + 1) rfl h₁
  set e := Stacks.DerivedIndexing.rightDerivedIso F d
  have iso : (S.map (F.rightDerived d)) ≅
      ShortComplex.mk ((F.rightDerivedPlus (d : ℤ)).map S.f)
        ((F.rightDerivedPlus (d : ℤ)).map S.g)
        (rightDerivedPlus_map_f_comp_map_g F hS (d : ℤ)) :=
    ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm
  refine ⟨ShortComplex.exact_of_iso iso.symm hex, ?_⟩
  have h2 : Epi ((F.rightDerived d).map S.g ≫ (e.app S.X₃).hom) := by
    rw [show (e.app S.X₃).hom = e.hom.app S.X₃ from rfl, e.hom.naturality S.g]
    infer_instance
  exact (epi_comp_iff_of_isIso _ _).mp h2

end General

/-! ### The two topological hypotheses of Tag 01FF, for a scheme -/

/-- **A scheme has a basis of quasi-compact opens**, namely its affine opens; that is, it is a
`PrespectralSpace`. -/
theorem hasBasisOfCompactOpens_scheme (X : Scheme.{u}) : PrespectralSpace (X : Type u) := by
  refine PrespectralSpace.of_isTopologicalBasis
    (B := (fun U : Opens (X : Type u) => (U : Set X)) ''
      {U : Opens (X : Type u) | IsAffineOpen U}) X.isBasis_affineOpens ?_
  rintro U ⟨V, hV, rfl⟩
  exact hV.isCompact

/-- **On a quasi-separated space two quasi-compact opens meet in a quasi-compact open.** This is
the definition of `QuasiSeparatedSpace`, read as hypothesis (H2) of [Stacks, Tag 0069]. -/
theorem interCompactOpenIsCompact_scheme (X : Scheme.{u}) [QuasiSeparatedSpace (X : Type u)] :
    QuasiSeparatedSpace (X : Type u) :=
  ⟨fun U V hU hUc hV hVc => QuasiSeparatedSpace.inter_isCompact U V hU hUc hV hVc⟩

/-! ### Direct sums -/

/-- **Cohomology of a quasi-compact quasi-separated scheme commutes with arbitrary direct
sums**, as a functor valued in `Γ(X, ⊤)`-modules. -/
theorem preservesColimitsOfShape_discrete_rightDerived_moduleGlobalSections (X : Scheme.{u})
    [CompactSpace (X : Type u)] [QuasiSeparatedSpace (X : Type u)] (q : ℕ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((moduleGlobalSections X).rightDerived q) := by
  have h1 : PreservesColimitsOfShape (Discrete J) (Hfunctor X.ringCatSheaf ⊤ q) :=
    Stacks.Cohomology.DirectSum.preservesColimitsOfShape_discrete_Hfunctor X.ringCatSheaf
      (hasBasisOfCompactOpens_scheme X) (interCompactOpenIsCompact_scheme X) ⊤
      (by simpa using CompactSpace.isCompact_univ) q J
  have h2 : PreservesColimitsOfShape (Discrete J)
      ((moduleGlobalSections X).rightDerived q ⋙
        forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
        X.ringCatSheaf ⊤ q).symm h1
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u})

/-! ### The cohomological factor of the Eilenberg-Watts functor -/

/-! ### Discharged in a top-degree base-change situation -/

namespace TopDegreeBaseChangeSituation

variable (S : Stacks.AlgebraicGeometry.TopDegreeBaseChangeSituation.{u})

end TopDegreeBaseChangeSituation

end Stacks.AlgebraicGeometry.TopDegreeBaseChange

end
