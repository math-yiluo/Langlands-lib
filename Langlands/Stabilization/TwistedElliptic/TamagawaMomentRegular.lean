import Langlands.Representation.Hecke.UnitaryCornerCharacter
import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Stabilization.TwistedElliptic.TamagawaMomentSpectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The identity trace of a spherical algebra as a vector state -/

noncomputable section

open MeasureTheory Langlands.Hecke Langlands.Analysis
open scoped InnerProductSpace ComplexConjugate lp

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u

variable {G : Type u} [Group G]

section Permutation

variable (G) (I : Type*) [MulAction G I]

private def permRep : Representation ℂ G (ℓ²(I, ℂ)) where
  toFun g :=
    { toFun := fun f => ⟨fun i => f (g⁻¹ • i), by
        apply memℓp_gen
        exact (MulAction.toPerm g⁻¹ : Equiv.Perm I).summable_iff.mpr
          ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp f.property)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply lp.ext
    funext i
    change f ((1 : G)⁻¹ • i) = f i
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply lp.ext
    funext i
    change f ((g * h)⁻¹ • i) = f (h⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev, mul_smul]

private theorem perm_inner (g : G) (x y : ℓ²(I, ℂ)) :
    ⟪permRep G I g x, permRep G I g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact (MulAction.toPerm g⁻¹ : Equiv.Perm I).tsum_eq (fun i => ⟪x i, y i⟫_ℂ)

private theorem perm_single [DecidableEq I] (g : G) (i : I) :
    permRep G I g (lp.single 2 i 1) = lp.single 2 (g • i) 1 := by
  apply lp.ext
  funext j
  change (lp.single 2 i 1 : ℓ²(I, ℂ)) (g⁻¹ • j) = _
  by_cases h : j = g • i
  · rw [inv_smul_eq_iff.mpr h, h, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ (mt inv_smul_eq_iff.mp h), lp.single_apply_ne _ _ _ h]

end Permutation

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

section Fixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ρ : Representation ℂ G E) (hρ : ∀ (g : G) (x y : E), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
  {P : Submodule ℂ E} (hc : IsClosed (P : Set E)) (hi : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P)
  [CompleteSpace (fixedIn ρ P (K : Set G))]

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] [CompleteSpace (fixedIn ρ P (K : Set G))] in
private theorem inner_fixed (f : HeckeAlgebra.Corner μ K hK) (x y : fixedIn ρ P (K : Set G)) :
    ⟪x, fixedCornerOperator μ K hK ρ hρ hc hi f y⟫_ℂ =
      ∫ g, f g * ⟪(x : E), ρ g (y : E)⟫_ℂ ∂μ :=
  inner_cornerAction_smoothPart μ K hK ρ f (fixedInToSmoothFixed K ρ P y) x

private def fixedStar : HeckeAlgebra.Corner μ K hK →⋆ₐ[ℂ]
    (fixedIn ρ P (K : Set G) →L[ℂ] fixedIn ρ P (K : Set G)) where
  toFun := fixedCornerOperator μ K hK ρ hρ hc hi
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [coe_fixedCornerOperator_apply, map_one]
    rfl
  map_mul' := fixedCornerOperator_mul μ K hK ρ hρ hc hi
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [coe_fixedCornerOperator_apply, map_zero]
    rfl
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [coe_fixedCornerOperator_apply, map_add]
    rfl
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [coe_fixedCornerOperator_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [← inner_conj_symm, inner_fixed, inner_fixed, ← integral_conj,
      ← integral_inv_eq_self _ μ]
    apply integral_congr_ae
    filter_upwards with g
    rw [HeckeAlgebra.Corner.star_apply, inv_inv, map_mul, starRingEnd_self_apply,
      inner_conj_symm, ← hρ g (ρ g⁻¹ (x : E)) y, Representation.self_inv_apply]

end Fixed

set_option maxHeartbeats 900000 in
/-- The square norm from the identity trace of the commutative corner is an
integral of squared characters against a probability measure. -/
theorem exists_corner_spectrum (h1 : μ (K : Set G) = 1)
    (hcomm : ∀ a b : HeckeAlgebra.Corner μ K hK, a * b = b * a) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (ν : Measure X) (_ : IsProbabilityMeasure ν)
      (χ : X → HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ),
      (∀ a, Continuous fun x => χ x a) ∧ (∀ x a, χ x (star a) = conj (χ x a)) ∧
      ∀ a, (∫ x, ‖χ x a‖ ^ 2 ∂ν) = ((star a * a) 1).re := by
  classical
  let I := G ⧸ K.toSubgroup
  let i : I := QuotientGroup.mk (1 : G)
  let ρ := permRep G I
  have hρ := perm_inner G I
  let P : Submodule ℂ (ℓ²(I, ℂ)) := ⊤
  have hc : IsClosed (P : Set (ℓ²(I, ℂ))) := isClosed_univ
  have hi : ∀ (g : G), ∀ x ∈ P, ρ g x ∈ P := fun _ _ _ => Submodule.mem_top
  have : CompleteSpace (fixedIn ρ P (K : Set G)) :=
    (isClosed_fixedIn ρ hρ hc _).completeSpace_coe
  have hgi (g : G) : i = g • i ↔ g ∈ (K : Set G) := by
    change ((1 : G) : G ⧸ K.toSubgroup) = ↑(g * 1) ↔ _
    rw [QuotientGroup.eq, inv_one, one_mul, mul_one]
    rfl
  let v : fixedIn ρ P (K : Set G) :=
    ⟨lp.single 2 i 1, Submodule.mem_top, fun g hg => by
      change permRep G I g _ = _
      rw [perm_single, ← (hgi g).mpr hg]⟩
  have hv : ‖v‖ = 1 := by
    change ‖(lp.single 2 i 1 : ℓ²(I, ℂ))‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  let T := fixedStar μ K hK ρ hρ hc hi
  have hT (f : HeckeAlgebra.Corner μ K hK) : ⟪v, T f v⟫_ℂ = f 1 := by
    change ⟪v, fixedCornerOperator μ K hK ρ hρ hc hi f v⟫_ℂ = _
    rw [inner_fixed]
    have he : (fun g => f g * ⟪(v : ℓ²(I, ℂ)), ρ g (v : ℓ²(I, ℂ))⟫_ℂ) =
        (K : Set G).indicator (fun _ => f 1) := by
      funext g
      change f g * ⟪(lp.single 2 i 1 : ℓ²(I, ℂ)), permRep G I g (lp.single 2 i 1)⟫_ℂ = _
      rw [perm_single, lp.inner_single_left]
      by_cases hg : g ∈ (K : Set G)
      · rw [Set.indicator_of_mem hg, ← (hgi g).mpr hg, lp.single_apply_self]
        have hf := HeckeAlgebra.Corner.leftInvariant μ K hK f ⟨g, hg⟩ 1
        simpa using hf
      · rw [Set.indicator_of_notMem hg, lp.single_apply_ne _ _ _ (mt (hgi g).mp hg)]
        simp
    rw [he, integral_indicator_const _ K.isOpen.measurableSet, Measure.real, h1]
    simp
  obtain ⟨X, t, c, s, m, b, ν, hp, χ, hχ, hstar, hsq⟩ := exists_moment_spectrum hcomm T v hv
  exact ⟨X, t, c, s, m, b, ν, hp, χ, hχ, hstar, fun a => by rw [hsq, hT]⟩

end Langlands.Stabilization.TwistedElliptic.TraceDensity
