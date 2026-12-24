import Langlands.TraceFormula.TwistedParabolic.ConeVolume

/-! # Descent of signed cone polynomiality along a surjection of indices -/

noncomputable section

open MeasureTheory

namespace Langlands.Analysis.ConeIntegral

open Global PolyExpLimit

variable {ι κ : Type} (p : κ → ι)

/-- Repeat each coordinate on its fibre. -/
def repeatCoord : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) := LinearMap.pi fun j => LinearMap.proj (p j)

theorem repeatCoord_injective (hp : Function.Surjective p) : Function.Injective (repeatCoord p) := by
  intro x y h
  funext i
  obtain ⟨j, rfl⟩ := hp i
  exact congrFun h j

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : ι → (ι → ℝ) →ₗ[ℝ] ℝ} {A : κ → (κ → ℝ) →ₗ[ℝ] ℝ}
  (ha : ∀ j y, A j (repeatCoord p y) = a (p j) y)

local notation "w₀" => (fun i : ι => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ))
local notation "W₀" => (fun j : κ => (LinearMap.proj j : (κ → ℝ) →ₗ[ℝ] ℝ))
local notation "r₀" => repeatCoord p
local notation "P₀" => fun S : Finset ι => Finset.univ.filter (fun j => p j ∈ S)

include ha

theorem mixed_repeatCoord (S : Finset ι) (y : ι → ℝ) :
    mixed A W₀ (P₀ S) (r₀ y) = r₀ (mixed a w₀ S y) := by
  funext j
  change _ = mixed a w₀ S y (p j)
  simp only [mixed_apply, Finset.mem_filter, Finset.mem_univ, true_and, ha]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem gammaProd_repeatCoord_ne_zero (hp : Function.Surjective p) (y x : ι → ℝ) :
    gammaProd A W₀ (r₀ y) (r₀ x) ≠ 0 ↔ gammaProd a w₀ y x ≠ 0 := by
  simp only [gammaProd, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, ha]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := hp i
    exact h j
  · exact fun h j => h (p j)

/-- A compatible root system on the fibre-constant coordinates inherits the
mixed basis condition, bounded support and a common negative form. -/
theorem signedVolume_mem_homPol_of_surjective (hp : Function.Surjective p)
    (m : Measure (ι → ℝ)) [m.IsAddHaarMeasure]
    (hb : ∀ S : Finset κ, Function.Bijective (mixed A W₀ S))
    (hbdd : ∀ x : κ → ℝ, ∃ R : ℝ, ∀ h, gammaProd A W₀ h x ≠ 0 → ‖h‖ ≤ R)
    (ν : (κ → ℝ) →ₗ[ℝ] ℝ) (hν : ∀ S i h, mixed A W₀ S h = bvec i → ν h < 0) :
    signedVolume m a w₀ ∈ homPol (ι → ℝ) (Fintype.card ι) := by
  rw [← Module.finrank_pi ℝ (ι := ι)]
  refine signedVolume_mem_homPol m ?_ ?_ (ν.comp (r₀)) ?_
  · intro S
    have hi : Function.Injective (mixed a w₀ S) := by
      intro x y he
      apply repeatCoord_injective p hp
      apply (hb (P₀ S)).1
      rw [mixed_repeatCoord p ha, mixed_repeatCoord p ha, he]
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  · intro x
    obtain ⟨R,hR⟩ := hbdd (r₀ x)
    refine ⟨R, fun y hy => le_trans ?_ (hR (r₀ y) ((gammaProd_repeatCoord_ne_zero p ha hp y x).mpr hy))⟩
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    obtain ⟨j,rfl⟩ := hp i
    exact norm_le_pi_norm (r₀ y) j
  · intro S i y hy
    let e := mixedEquiv hb (P₀ S)
    have he : e (r₀ y) = r₀ (bvec i) := (mixed_repeatCoord p ha S y).trans (congrArg (r₀) hy)
    let L := ν.comp e.symm.toLinearMap
    have hn (j : κ) : L (bvec j) < 0 := hν (P₀ S) j _ (e.apply_symm_apply _)
    have hL : (ν.comp (r₀)) y = L (r₀ (bvec i)) := by
      rw [← he]
      exact (congrArg ν (e.symm_apply_apply (r₀ y))).symm
    rw [hL, linear_apply_eq_sum, ← neg_pos, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun j _ => ?_) ?_
    · change 0 ≤ -(bvec i (p j) * L (bvec j))
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by unfold bvec; split <;> simp) (hn j).le)
    · obtain ⟨j,hj⟩ := hp i
      refine ⟨j, Finset.mem_univ _, ?_⟩
      change 0 < -(bvec i (p j) * L (bvec j))
      simpa [bvec, hj] using hn j

end Langlands.Analysis.ConeIntegral
