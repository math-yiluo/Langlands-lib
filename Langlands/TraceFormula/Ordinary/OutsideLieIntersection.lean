import Langlands.Stabilization.Local.WeightedCharacters.AdjointWeight
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Intersections of closed complex matrix subgroups in the adjoint model -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter NormedSpace Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Matrix.Norms.Operator Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Adjoint
variable {n : ℕ} {G H : Subgroup (ComplexGL n)} {X : Mat n}

/-- The matrix exponential with its inverse. -/
def expGL (X : Mat n) : ComplexGL n where
  val := exp X
  inv := exp (-X)
  val_inv := (exp_add_of_commute (Commute.refl X).neg_right).symm.trans (by simp)
  inv_val := (exp_add_of_commute (Commute.refl X).neg_left).symm.trans (by simp)

theorem continuous_expGL : Continuous (expGL : Mat n → ComplexGL n) :=
  Units.continuous_iff.mpr ⟨exp_continuous, exp_continuous.comp continuous_neg⟩

private theorem local_log : ∃ l : Mat n → Mat n, l 1 = 0 ∧
    HasFDerivAt l (1 : Mat n →L[ℂ] Mat n) 1 ∧ ∀ᶠ Y in 𝓝 (1 : Mat n), exp (l Y) = Y := by
  let e := ContinuousLinearEquiv.refl ℂ (Mat n)
  have h : HasStrictFDerivAt exp (e : Mat n →L[ℂ] Mat n) 0 := hasStrictFDerivAt_exp_zero
  refine ⟨h.localInverse exp e 0, ?_, ?_, ?_⟩
  · simpa only [exp_zero] using h.localInverse_apply_image
  · rw [← exp_zero (𝔸 := Mat n)]
    exact h.to_localInverse.hasFDerivAt
  · simpa only [exp_zero] using! h.eventually_right_inverse

private theorem tendsto_log_slope {f : ℂ → Mat n} (hf : f 0 = 0) (hd : HasDerivAt f X 0) :
    Tendsto (fun j : ℕ => j • f (1 / (j : ℂ))) atTop (𝓝 X) := by
  have ht : Tendsto (fun j : ℕ => 1 / (j : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr hj.ne')
  simpa only [Function.comp_def, zero_add, hf, sub_zero, one_div, inv_inv, Nat.cast_smul_eq_nsmul]
    using! hd.tendsto_slope_zero.comp ht

theorem expGL_mem (hG : IsClosed (G : Set (ComplexGL n))) (hX : X ∈ matrixLie G) :
    expGL X ∈ G := by
  obtain ⟨c, hc, hc0, dc⟩ := hX
  obtain ⟨l, hl, dl, hel⟩ := local_log (n := n)
  let f := fun t : ℂ => (c t).val
  have hf : f 0 = 1 := by simp [f, hc0]
  have dl' : HasFDerivAt l (1 : Mat n →L[ℂ] Mat n) (f 0) := hf.symm ▸ dl
  have hd : HasDerivAt (l ∘ f) X 0 := dl'.comp_hasDerivAt 0 dc
  have ht := tendsto_log_slope (show (l ∘ f) 0 = 0 by rw [Function.comp_apply, hf, hl]) hd
  apply hG.mem_of_tendsto ((continuous_expGL.tendsto X).comp ht)
  have h1 : Tendsto f (𝓝 0) (𝓝 1) := hf ▸ dc.continuousAt
  filter_upwards [(h1.comp tendsto_one_div_atTop_nhds_zero_nat).eventually hel] with j hj
  have he : expGL (j • (l ∘ f) (1 / (j : ℂ))) = c (1 / (j : ℂ)) ^ j := by
    apply Units.ext
    change exp (j • l (f _)) = _
    rw [Units.val_pow_eq_pow_val]
    exact (exp_nsmul j (l (f (1 / (j : ℂ))))).trans (congrArg (· ^ j) hj)
  rw [Function.comp_apply, he]
  exact G.pow_mem (hc _) j

theorem mem_matrixLie_iff_expGL (hG : IsClosed (G : Set (ComplexGL n))) :
    X ∈ matrixLie G ↔ ∀ t : ℂ, expGL (t • X) ∈ G := by
  refine ⟨fun h t => expGL_mem hG ((matrixLie G).smul_mem t h), fun h => ?_⟩
  refine ⟨fun t => expGL (t • X), h, Units.ext ?_, ?_⟩
  · change exp ((0 : ℂ) • X) = 1
    rw [zero_smul, exp_zero]
  · simpa only [zero_smul, exp_zero, one_mul] using! hasDerivAt_exp_smul_const X (0 : ℂ)

theorem matrixLie_inf (hG : IsClosed (G : Set (ComplexGL n)))
    (hH : IsClosed (H : Set (ComplexGL n))) :
    matrixLie (G ⊓ H) = matrixLie G ⊓ matrixLie H := by
  ext Y
  rw [mem_matrixLie_iff_expGL (show IsClosed (↑(G ⊓ H) : Set (ComplexGL n)) from hG.inter hH),
    Submodule.mem_inf, mem_matrixLie_iff_expGL hG, mem_matrixLie_iff_expGL hH]
  exact forall_and

end Langlands.TraceFormula.Ordinary.OutsideRatios.Adjoint
