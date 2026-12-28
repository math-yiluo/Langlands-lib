import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTorusError

/-! # The torus weight and cutoff on pairs of orbital classes -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => G ⧸ diagonal F

/-- Evaluate a weight on pairs in `M ∖ G` using inversion from `G ⧸ M`. -/
def orbitalWeight (w : G → G → ℝ) (p : Q × Q) : ℝ := w p.1.out⁻¹ p.2.out⁻¹

/-- Left torus invariance gives descent and right integral invariance gives continuity. -/
theorem continuous_orbitalWeight (w : G → G → ℝ)
    (hm : ∀ (x y : G) (a b : diagonal F), w (a.val * x) (b.val * y) = w x y)
    (hk : ∀ (x y k l : G), k ∈ integral F → l ∈ integral F → w (x * k) (y * l) = w x y) :
    Continuous (orbitalWeight w) := by
  have hc : Continuous (Function.uncurry w) := by
    rw [continuous_iff_continuousAt]
    intro p
    have ho : IsOpen (integral F : Set G) := by
      rw [← truncationSet_zero]; exact (isClopen_truncationSet 0).isOpen
    have h₁ : ∀ᶠ z : G × G in 𝓝 p, p.1⁻¹ * z.1 ∈ integral F :=
      (show Continuous (fun z : G × G => p.1⁻¹ * z.1) by fun_prop).continuousAt.eventually
        (ho.eventually_mem (by simp))
    have h₂ : ∀ᶠ z : G × G in 𝓝 p, p.2⁻¹ * z.2 ∈ integral F :=
      (show Continuous (fun z : G × G => p.2⁻¹ * z.2) by fun_prop).continuousAt.eventually
        (ho.eventually_mem (by simp))
    apply tendsto_const_nhds.congr'
    filter_upwards [h₁, h₂] with z h₁ h₂
    change w p.1 p.2 = w z.1 z.2
    simpa only [mul_inv_cancel_left] using (hk p.1 p.2 _ _ h₁ h₂).symm
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := diagonal F)
  rw [← (hq.prodMap hq).continuous_comp_iff]
  have he : orbitalWeight w ∘ Prod.map (QuotientGroup.mk (s := diagonal F))
      (QuotientGroup.mk (s := diagonal F)) = fun p : G × G => w p.1⁻¹ p.2⁻¹ := by
    funext p
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (diagonal F) p.1
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (diagonal F) p.2
    simp only [Function.comp_apply, orbitalWeight, Prod.map_fst, Prod.map_snd, ha, hb,
      _root_.mul_inv_rev]
    exact hm _ _ a⁻¹ b⁻¹
  rw [he]
  exact hc.comp (show Continuous (fun p : G × G => (p.1⁻¹, p.2⁻¹)) by fun_prop)

omit [IsUltrametricDist F] in
/-- The two row norms scale by reciprocal factors. -/
theorem height_difference_diagonal (x : G) (a : diagonal F) :
    heightLower F (a.val * x) - heightUpper F (a.val * x) = heightLower F x - heightUpper F x := by
  have hd := a.val.property
  rw [det_fin_two, a.property.1, zero_mul, sub_zero] at hd
  have ha (i : Fin 2) : rowNorm F (a.val * x) i = ‖a.val.val i i‖ * rowNorm F x i := by
    fin_cases i <;> simp [rowNorm, Matrix.mul_apply, Fin.sum_univ_two,
      a.property.1, a.property.2, norm_mul, mul_max_of_nonneg _ _ (norm_nonneg _)]
  unfold heightLower heightUpper
  rw [sub_neg_eq_add, sub_neg_eq_add, ← Real.log_mul (rowNorm_pos _ _).ne' (rowNorm_pos _ _).ne',
    ← Real.log_mul (rowNorm_pos _ _).ne' (rowNorm_pos _ _).ne', ha, ha, mul_mul_mul_comm,
    ← norm_mul, hd, norm_one, one_mul]

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

include hℓ in
theorem volumeWeight_diagonal (x y : G) (a b : diagonal F) :
    volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) (a.val * x) (b.val * y) =
      volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x y := by
  rw [volumeWeight_smul_volume (inv_nonneg.mpr hℓ.le),
    volumeWeight_smul_volume (inv_nonneg.mpr hℓ.le), height_difference_diagonal,
    height_difference_diagonal]

include hℓ in
theorem continuous_orbitalVolume :
    Continuous (orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume))) := by
  apply continuous_orbitalWeight _ (volumeWeight_diagonal hℓ)
  intro x y k l hk hl
  simp only [volumeWeight, heightLower, heightUpper, rowNorm_mul x hk, rowNorm_mul y hl]

omit [IsUltrametricDist F] in
theorem diagonal_mul_comm (a b : diagonal F) : a * b = b * a := by
  obtain ⟨u, rfl⟩ := diagonalEquiv.surjective a
  obtain ⟨v, rfl⟩ := diagonalEquiv.surjective b
  rw [← map_mul, ← map_mul, mul_comm]

variable [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]

/-- Translating the representatives translates the set in the diagonal torus. -/
theorem measure_torusWindow_diagonal (x y : G) (a b : diagonal F) (T : ℝ) :
    dt (torusWindow (a.val * x) (b.val * y) T) = dt (torusWindow x y T) := by
  conv_rhs => rw [← measure_preimage_mul dt (a⁻¹ * b)]
  apply congrArg dt
  ext t
  have he : (a.val * x)⁻¹ * t.val * (b.val * y) = x⁻¹ * (a⁻¹ * b * t).val * y := by
    rw [mul_assoc a⁻¹ b t, diagonal_mul_comm b t, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, _root_.mul_inv_rev]
    simp only [mul_assoc]
  change (a.val * x)⁻¹ * t.val * (b.val * y) ∈ (truncationData F).truncationSet T ↔
    x⁻¹ * (a⁻¹ * b * t).val * y ∈ (truncationData F).truncationSet T
  rw [he]

theorem continuous_orbitalMass (T : ℝ) :
    Continuous (orbitalWeight (fun x y : G => dt.real (torusWindow x y T))) := by
  apply continuous_orbitalWeight
  · intro x y a b
    rw [Measure.real, Measure.real, measure_torusWindow_diagonal]
  intro x y k l hk hl
  apply congrArg dt.real
  ext t
  change (x * k)⁻¹ * t.val * (y * l) ∈ (truncationData F).truncationSet T ↔
    x⁻¹ * t.val * y ∈ (truncationData F).truncationSet T
  rw [mem_truncationSet_iff_radius, mem_truncationSet_iff_radius, _root_.mul_inv_rev, ← mul_assoc,
    cartanRadius_mul_right _ hl, mul_assoc k⁻¹, mul_assoc k⁻¹,
    cartanRadius_mul_left _ ((integral F).inv_mem hk)]

include hℓ in
theorem continuous_orbitalError (T : lattice F) :
    Continuous (orbitalWeight (fun x y : G => torusError dt ℓ x y T)) :=
  (continuous_orbitalMass dt T).sub (continuous_const.add
    (continuous_const.sub (continuous_orbitalVolume (F := F) hℓ)))

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
