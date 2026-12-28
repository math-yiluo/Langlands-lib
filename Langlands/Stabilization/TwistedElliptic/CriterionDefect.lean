import Langlands.Stabilization.TwistedElliptic.CriterionCover
import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof
import Langlands.Stabilization.TwistedElliptic.ChangeRepresentative
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori

/-! # Central defects of cochains on the stable cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

namespace Enlargement

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x : WidePoints P.H}

/-- A geometric point in the enlarged stable group lifts geometrically
modulo the centralizer of that group. -/
theorem exists_geometric_stable_lift {h : WidePoints P.H}
    (hi : h ∈ (wideMap P.i).range) (hg : h ∈ (diagonal P.H).range) :
    ∃ l : Geom R.CI, h * (wideMap P.stableCover (diagonal R.CI l))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F) := by
  obtain ⟨y, rfl⟩ := hi
  obtain ⟨u, rfl⟩ := RationalGeometric.diagonal_of_map P.closedI hg
  obtain ⟨l, hl⟩ := RationalGeometric.geometric_lift (π := P.stableCover)
    (Z := (SubgroupFunctor.range P.i).centralizer) (x := u ≫ P.i.hom.hom)
    (P.local_stable_lift ⟨u, rfl⟩)
  refine ⟨l, ?_⟩
  rw [wideMap_diagonal, wideMap_diagonal, ← map_inv, ← map_mul]
  exact (SubgroupFunctor.range P.i).centralizer.comp_mem _ hl

private theorem defect_product {H : Type*} [Group H] {Z : Subgroup H} {a b c x y z : H}
    (ha : a * x⁻¹ ∈ Z) (hb : b * y⁻¹ ∈ Z) (hc : c * z⁻¹ ∈ Z)
    (hx : ∀ t ∈ Z, Commute t x) (hd : a * b * c⁻¹ ∈ Z) : x * y * z⁻¹ ∈ Z := by
  have e : x * y * z⁻¹ = (b * y⁻¹)⁻¹ * (a * x⁻¹)⁻¹ * (a * b * c⁻¹) * (c * z⁻¹) := by
    calc _ = (b * y⁻¹)⁻¹ * x * (b * y⁻¹) * y * z⁻¹ := by
            rw [(hx _ hb).inv_left.eq]; group
         _ = _ := by group
  rw [e]
  exact mul_mem (mul_mem (mul_mem (inv_mem hb) (inv_mem ha)) hd) hc

/-- If a cochain on the stable cover lifts the discrepancy modulo the
stable centralizer, its defect is central on the cover. -/
theorem central_defect_of_discrepancy (D : TwistedInnerForm θ L) (x : WidePoints P.H)
    (m : Gal F → WidePoints R.CI)
    (hm : ∀ σ, P.discrepancy D x σ * (wideMap P.stableCover (m σ))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F))
    (σ τ : Gal F) :
    m σ * action R.CI σ (m τ) * (m (σ * τ))⁻¹ ∈ (center R.CI).carrier (TransporterConcrete.base F) := by
  have hd : P.discrepancy D x σ * action P.H σ (P.discrepancy D x τ) *
      (P.discrepancy D x (σ * τ))⁻¹ = P.constantPoint (defect D.u σ τ) := by
    calc
      _ = x * P.constantPoint (defect D.u σ τ) * x⁻¹ := by
        simp only [discrepancy, defect, constantPoint, MonoidHom.comp_apply, map_mul, map_inv,
          action_wideMap, action_diagonal_smul,
          show (action P.H σ * action P.H τ) x = action P.H σ (action P.H τ x) from rfl]
        group
      _ = _ := by rw [← (P.commute_constantPoint (D.defect_central σ τ) x).eq, mul_inv_cancel_right]
  have hb : action P.H σ (P.discrepancy D x τ) *
      (wideMap P.stableCover (action R.CI σ (m τ)))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F) := by
    rw [← action_wideMap, ← map_inv, ← map_mul]
    exact (SubgroupFunctor.range P.i).centralizer.comp_mem (TransporterConcrete.rho σ) (hm τ)
  apply (enlargementCoverKernel P _).1
  change wideMap P.stableCover (_ * _ * _⁻¹) ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F)
  rw [map_mul, map_mul, map_inv]
  refine defect_product (hm σ) hb (hm (σ * τ)) ?_ ?_
  · intro t ht
    have he := ht _ (𝟙 _) _ (P.stableCover_mem (m σ))
    rw [Category.id_comp] at he
    exact he
  · rw [hd]
    exact TransporterConcrete.center_mem_centralizer _ ((enlargementCentre P).1 _ (D.defect_central σ τ))

namespace Factorization.CoverReduction

variable {A : P.Factorization D x} {z : R.AmbientH0} (C : A.CoverReduction z)

/-- Choose a geometric lift of the corrected torus cochain, constant
on each fibre of that cochain. -/
theorem exists_lift_c : ∃ l : Gal F → Geom R.CI, IsLocallyConstant l ∧
    ∀ σ, P.constantPoint (C.c σ) * (wideMap P.stableCover (diagonal R.CI (l σ)))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F) := by
  classical
  have key : ∀ c : Geom L.group, ∃ l : Geom R.CI, c ∈ Set.range C.c →
      P.constantPoint c * (wideMap P.stableCover (diagonal R.CI l))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F) := by
    intro c
    by_cases hc : c ∈ Set.range C.c
    · obtain ⟨σ, rfl⟩ := hc
      have hi : P.constantPoint (C.c σ) ∈ (wideMap P.i).range := by
        rw [← C.stable_eq]
        exact mul_mem (mul_mem (inv_mem (P.stableTorus_mem C.a)) (P.stableTorus_mem _))
          (P.toAdelicPair.action_mem_range σ _ (P.stableTorus_mem C.a))
      have hg : P.constantPoint (C.c σ) ∈ (diagonal P.H).range := by
        rw [constantPoint, MonoidHom.comp_apply, wideMap_diagonal]
        exact ⟨_, rfl⟩
      obtain ⟨l, hl⟩ := exists_geometric_stable_lift hi hg
      exact ⟨l, fun _ => hl⟩
    · exact ⟨1, fun h => absurd h hc⟩
  choose l hl using key
  exact ⟨_, C.c_cont.comp l, fun σ => hl _ ⟨σ, rfl⟩⟩

end Factorization.CoverReduction
end Enlargement
end Langlands.Stabilization.TwistedElliptic
