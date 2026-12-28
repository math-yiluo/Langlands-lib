import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoQuotientMeasure
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitMeasurable
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalRegular

/-! # Compact support on regular split orbits of SL₂ -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The eigenvalue difference on the split torus. -/
def eigenGap (γ : diagonal F) : F := γ.val.val 0 0 - γ.val.val 1 1

theorem discriminant_eq_neg_gap_sq (γ : diagonal F) : discriminant F γ = -(eigenGap γ) ^ 2 := by
  obtain ⟨a, rfl⟩ := (diagonalEquiv (F := F)).surjective γ
  exact discriminant_diagUnit a

/-- Subtraction of the second eigenvalue leaves the first spectral projector scaled by
`eigenGap`. -/
theorem conjugate_sub_scalar (x : G) (γ : diagonal F) (i j : Fin 2) :
    x.val i 0 * eigenGap γ * (x⁻¹).val 0 j =
      (x * γ.val * x⁻¹).val i j - γ.val.val 1 1 * (1 : G).val i j := by
  have h : x.val i 0 * (x⁻¹).val 0 j + x.val i 1 * (x⁻¹).val 1 j = (1 : G).val i j := by
    have he := congrArg (fun z : G => z.val i j) (mul_inv_cancel x)
    change (x.val * (x⁻¹).val) i j = (1 : G).val i j at he
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using he
  rw [← h]
  change _ = (x.val * γ.val.val * (x⁻¹).val) i j - _
  simp only [eigenGap, Matrix.mul_apply, Fin.sum_univ_two,
    γ.property.1, γ.property.2]
  ring

variable [IsUltrametricDist F]

/-- Bound the size of the spectral projector in terms of the conjugated element. -/
theorem gap_mul_exp_width_le (γ : diagonal F) (q : Q) :
    ‖eigenGap γ‖ * Real.exp (quotientWidth q) ≤
      max (cartanRadius (splitConjugacy (γ, q))) ‖γ.val.val 1 1‖ := by
  let x := q.out
  let R := max (cartanRadius (splitConjugacy (γ, q))) ‖γ.val.val 1 1‖
  have hb (i j : Fin 2) : ‖x.val i 0 * eigenGap γ * (x⁻¹).val 0 j‖ ≤ R := by
    rw [conjugate_sub_scalar, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact ((cartanRadius_le_iff (splitConjugacy (γ,q)) _).mp le_rfl i j).trans (le_max_left _ _)
    · rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((integral F).one_mem i j)).trans
        (le_max_right _ _)
  have hx : rowNorm F x⁻¹ 1 = max ‖x.val 0 0‖ ‖x.val 1 0‖ := by
    simp [rowNorm, adjugate_fin_two, max_comm]
  have hw : Real.exp (quotientWidth q) = rowNorm F x⁻¹ 0 * rowNorm F x⁻¹ 1 := by
    unfold quotientWidth heightLower heightUpper
    rw [sub_neg_eq_add, Real.exp_add, Real.exp_log (rowNorm_pos _ _), Real.exp_log (rowNorm_pos _ _)]
  rw [hw, mul_comm (rowNorm F x⁻¹ 0), ← mul_assoc, mul_comm ‖eigenGap γ‖, hx,
    max_mul_of_nonneg _ _ (norm_nonneg _), rowNorm,
    max_mul_of_nonneg _ _ ((norm_nonneg _).trans (le_max_left _ _)),
    mul_max_of_nonneg _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_max_of_nonneg _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [norm_mul] at hb
  exact max_le (max_le (hb 0 0) (hb 0 1)) (max_le (hb 1 0) (hb 1 1))

variable [LocallyCompactSpace F]

/-- Every width sublevel is compact, by lifting to the zero-height slice. -/
theorem isCompact_quotientWidth_le (r : ℝ) : IsCompact {q : Q | quotientWidth q ≤ r} := by
  refine ((isCompact_truncationSet r).image (QuotientGroup.continuous_mk (N := diagonal F))).of_isClosed_subset
    (isClosed_le continuous_quotientWidth continuous_const) ?_
  intro q hq
  obtain ⟨a, ha⟩ := (mem_lattice_iff F _).mp ((lattice F).neg_mem (heightLower_mem q.out⁻¹))
  let t := diagUnit a
  let x := q.out * t.val⁻¹
  have hx : x ∈ heightSlice F := by
    change heightLower F (q.out * t.val⁻¹)⁻¹ = 0
    rw [_root_.mul_inv_rev, inv_inv, heightLower_diagonal, show height F t = _ from ha,
      neg_add_cancel]
  have he : (QuotientGroup.mk x : Q) = q := by
    rw [show x = q.out * t.val⁻¹ from rfl,
      QuotientGroup.mk_mul_of_mem _ ((diagonal F).inv_mem t.property), QuotientGroup.out_eq']
  refine ⟨x, ?_, he⟩
  rw [mem_truncationSet_iff_radius, ← exp_quotientWidth_of_mem hx, he]
  exact Real.exp_le_exp.mpr (le_trans hq (le_abs_self _))

/-- Regular conjugation pulls compact sets back to compact sets. -/
theorem isCompact_preimage_splitConjugacy {γ : diagonal F} (hγ : discriminant F γ ≠ 0)
    {K : Set G} (hK : IsCompact K) : IsCompact ((fun q : Q => splitConjugacy (γ, q)) ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_cartanRadius.continuousOn
  have hg : 0 < ‖eigenGap γ‖ := norm_pos_iff.mpr fun he => hγ (by
    rw [discriminant_eq_neg_gap_sq, he]; norm_num)
  refine (isCompact_quotientWidth_le (max R ‖γ.val.val 1 1‖ / ‖eigenGap γ‖)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_splitConjugacy.comp (continuous_const.prodMk continuous_id))) ?_
  intro q hq
  have h := (gap_mul_exp_width_le γ q).trans
    (max_le_max (hR (Set.mem_image_of_mem _ hq)) le_rfl)
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((Real.add_one_le_exp _).trans ((le_div_iff₀ hg).mpr (by rwa [mul_comm])))

/-- Both coordinates of a nonzero orbital product are confined to compact sets. -/
theorem hasCompactSupport_orbitalDensity {γ : diagonal F} (hγ : discriminant F γ ≠ 0)
    {f₁ f₂ : G → ℂ} (hk₁ : HasCompactSupport f₁) (hk₂ : HasCompactSupport f₂) :
    HasCompactSupport (orbitalDensity f₁ f₂ γ) := by
  have hk := (isCompact_preimage_splitConjugacy hγ hk₁.isCompact).prod
    (isCompact_preimage_splitConjugacy hγ hk₂.isCompact)
  refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ ?_)
  · intro p hp
    have h := mul_ne_zero_iff.mp (show f₁ (splitConjugacy (γ,p.1)) *
      conj (f₂ (splitConjugacy (γ,p.2))) ≠ 0 from hp)
    exact ⟨subset_tsupport _ h.1, subset_tsupport _ (fun he => h.2 (by rw [he, map_zero]))⟩
  · have hc : Continuous (fun q : Q => splitConjugacy (γ,q)) :=
      continuous_splitConjugacy.comp (continuous_const.prodMk continuous_id)
    exact ((isClosed_tsupport _).preimage hc).prod ((isClosed_tsupport _).preimage hc)

omit [LocallyCompactSpace F] in
/-- The lattice weight descends continuously even before its constant is evaluated. -/
theorem continuous_orbitalConstant {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hΛ : lattice F = AddSubgroup.zmultiples ℓ) :
    Continuous (fun p : Q × Q => constantWeight F p.1.out⁻¹ p.2.out⁻¹) := by
  have hc (g : ℂ → ℝ) : Continuous (fun p : Q × Q => g (constantWeight F p.1.out⁻¹ p.2.out⁻¹)) := by
    apply continuous_orbitalWeight (fun x y => g (constantWeight F x y))
    · intro x y a b
      have h : (fun T : lattice F => truncatedWeight F (a.val * x) (b.val * y) T) =
          fun T : lattice F => truncatedWeight F x y T := by
        funext T
        rw [truncatedWeight_eq hℓ hΛ, truncatedWeight_eq hℓ hΛ, volumeWeight_diagonal hℓ]
      unfold constantWeight
      rw [h]
    · intro x y k l hk hl
      simp only [constantWeight, truncatedWeight, pointLower, pointUpper, heightLower, heightUpper,
        rowNorm_mul x hk, rowNorm_mul y hl]
  have h := (Complex.continuous_ofReal.comp (hc Complex.re)).add
    ((Complex.continuous_ofReal.comp (hc Complex.im)).mul (continuous_const (y := Complex.I)))
  convert h using 1
  funext p
  exact (Complex.re_add_im _).symm

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

theorem finiteOnCompacts_of_weil (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hw : IsWeilQuotient F dg dt dq) : IsFiniteMeasureOnCompacts dq := by
  rw [eq_sliceMeasure dg dt dq ht hw]
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_quotientWidth.continuousOn
  exact lt_of_le_of_lt (measure_mono fun q hq =>
    (hR (Set.mem_image_of_mem _ hq)).trans (le_max_left R 0))
    (sliceMeasure_quotientWidth dg (le_max_right R 0)).2

set_option maxHeartbeats 500000 in
/-- The three absolute integrals for a fixed regular split element. -/
theorem integrable_regular_split (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hw : IsWeilQuotient F dg dt dq) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hΛ : lattice F = AddSubgroup.zmultiples ℓ) {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (hk₁ : HasCompactSupport f₁)
    (h₂ : Continuous f₂) (hk₂ : HasCompactSupport f₂)
    (γ : diagonal F) (hγ : discriminant F γ ≠ 0) :
    Integrable (orbitalDensity f₁ f₂ γ) (dq.prod dq) ∧
    Integrable (fun p : Q × Q => orbitalDensity f₁ f₂ γ p *
      constantWeight F p.1.out⁻¹ p.2.out⁻¹) (dq.prod dq) ∧
    Integrable (volumeDensity (ENNReal.ofReal ℓ⁻¹ • volume) f₁ f₂ γ) (dq.prod dq) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q := opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
    (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have := finiteOnCompacts_of_weil dg dt dq ht hw
  have hc' := (continuous_orbitalDensity h₁ h₂).comp
    (show Continuous (fun p : Q × Q => (γ,p)) from continuous_const.prodMk continuous_id)
  have hc : Continuous (orbitalDensity f₁ f₂ γ) := hc'
  have hk := hasCompactSupport_orbitalDensity hγ hk₁ hk₂
  have hconst := continuous_orbitalConstant hℓ hΛ
  have hvol := Complex.continuous_ofReal.comp (continuous_orbitalVolume (F := F) hℓ)
  have hi := hc.integrable_of_hasCompactSupport (μ := dq.prod dq) hk
  have hi' := (hc.mul hconst).integrable_of_hasCompactSupport (μ := dq.prod dq) hk.mul_right
  have hi'' := (hc.mul hvol).integrable_of_hasCompactSupport (μ := dq.prod dq) hk.mul_right
  exact ⟨hi, hi', hi''⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
