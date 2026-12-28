import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoUnfolded

/-! # From the central quotient to the group integral in the local kernel -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace

section Central

variable {H : Type*} [Group H] [MeasurableSpace H] {Z : Subgroup H}

/-- Integration of an invariant function for the pushforward quotient measure. -/
theorem integral_onQuotient_map [Z.Normal] (μ : Measure H) {f : H → ℂ}
    (hf : Measurable f) (hi : IsEquivariant Z 1 f) :
    (∫ q : H ⧸ Z, onQuotient f q ∂μ.map QuotientGroup.mk) = ∫ x, f x ∂μ := by
  have he : (onQuotient f : H ⧸ Z → ℂ) ∘ QuotientGroup.mk = f := funext (onQuotient_mk hi)
  have hm : Measurable (onQuotient f : H ⧸ Z → ℂ) := by
    rw [QuotientGroup.measurable_from_quotient, he]
    exact hf
  rw [integral_map QuotientGroup.measurable_coe.aemeasurable hm.aestronglyMeasurable]
  exact congrArg (fun g => ∫ x, g x ∂μ) he

variable [MeasurableMul₂ H] [MeasurableInv H] (μ : Measure H) [μ.IsMulLeftInvariant]
  {ζ : Z →* Circle} {f₁ f₂ : H → ℂ}

omit [MeasurableInv H] in
/-- After translation the diagonal kernel is an integral of the conjugated test. -/
theorem kernel_diagonal_map [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (he₁ : IsEquivariant Z ζ f₁) (he₂ : IsEquivariant Z ζ f₂) (y : H) :
    kernel (μ.map (QuotientGroup.mk (s := Z))) f₁ f₂ y y =
      ∫ x, f₁ x * conj (f₂ (y⁻¹ * x * y)) ∂μ := by
  rw [kernel, integral_onQuotient_map μ (by fun_prop)
    (isEquivariant_kernelIntegrand hZ he₁ he₂ y y)]
  conv_rhs => rw [← integral_mul_left_eq_self _ y]
  simp only [inv_mul_cancel_left]

variable [SigmaFinite μ]

/-- Pull back both integrals when the cutoff is invariant under the central subgroup. -/
theorem truncatedKernel_map [Z.Normal] (hZ : Z ≤ Subgroup.center H)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (he₁ : IsEquivariant Z ζ f₁) (he₂ : IsEquivariant Z ζ f₂)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (D : TruncationData H W) (T : W)
    (hm : Measurable (D.truncation T))
    (hc : ∀ (z : Z) y, D.truncation T (z.val * y) = D.truncation T y) :
    truncatedKernel (μ.map (QuotientGroup.mk (s := Z))) (μ.map (QuotientGroup.mk (s := Z)))
      D f₁ f₂ T = ∫ y, ∫ x, f₁ x * conj (f₂ (y⁻¹ * x * y)) * D.truncation T y ∂μ ∂μ := by
  let g (y : H) := ∫ x, f₁ x * conj (f₂ (y⁻¹ * x * y)) ∂μ
  have hg : Measurable g := by
    have hp : Measurable (fun p : H × H => f₁ p.2 * conj (f₂ (p.1⁻¹ * p.2 * p.1))) := by fun_prop
    exact (hp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hi : IsEquivariant Z 1 (fun y => g y * D.truncation T y) := by
    intro z y
    have he : g (z.val * y) = g y := by
      apply integral_congr_ae
      filter_upwards with x
      have hz := Subgroup.mem_center_iff.mp (hZ z.property) x
      have hconj : (z.val * y)⁻¹ * x * (z.val * y) = y⁻¹ * x * y := by
        rw [_root_.mul_inv_rev, ← mul_assoc _ z.val y, mul_assoc _ x z.val, hz]
        group
      rw [hconj]
    simp only [he, hc, MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul]
  simp only [truncatedKernel, kernel_diagonal_map μ hZ h₁ h₂ he₁ he₂, integral_mul_const]
  exact integral_onQuotient_map μ (hg.mul hm) hi

end Central

namespace SLTwo

section Center
variable {F : Type*} [NormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F

theorem center_le_integral : Subgroup.center G ≤ integral F := by
  intro z hz
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  have hn : ‖r‖ ≤ 1 := by
    have hh := congrArg norm hr
    simp only [Fintype.card_fin, norm_pow, norm_one] at hh
    nlinarith
  intro i j
  rw [← he, Matrix.scalar_apply, Matrix.diagonal_apply]
  split <;> simp [hn]

theorem truncation_center (T : ℝ) (z : Subgroup.center G) (y : G) :
    (truncationData F).truncation T (z.val * y) = (truncationData F).truncation T y := by
  simp [TruncationData.truncation_apply, mem_truncationSet_iff_radius,
    cartanRadius_mul_left y (center_le_integral z.property)]

theorem continuous_truncation (T : ℝ) : Continuous ((truncationData F).truncation T) := by
  unfold TruncationData.truncation
  exact continuous_indicator (by simp [isClopen_truncationSet T]) continuous_const.continuousOn

end Center

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- Integral on the group in the variable to which Weyl integration applies. -/
def groupTruncation (f₁ f₂ : G → ℂ) (T : ℝ) : ℂ :=
  ∫ x, ∫ y, f₁ x * conj (f₂ (y⁻¹ * x * y)) * (truncationData F).truncation T y ∂dg ∂dg

omit [IsUltrametricDist F] [MeasurableSpace G] [BorelSpace G] in
theorem secondCountable_group : SecondCountableTopology G := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → F))
  exact SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

theorem integrable_groupDensity {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hk : HasCompactSupport f₁) (T : ℝ) : Integrable
      (fun z : G × G => ellipticDensity f₁ f₂ z * (truncationData F).truncation T z.2)
      (dg.prod dg) := by
  have := secondCountable_group (F := F)
  have hc : Continuous (fun z : G × G => ellipticDensity f₁ f₂ z *
      (truncationData F).truncation T z.2) := by
    have ht := continuous_truncation (F := F) T
    unfold ellipticDensity
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hk.prod (isCompact_truncationSet T))
  intro z hz
  change ellipticDensity f₁ f₂ z * (truncationData F).truncation T z.2 ≠ 0 at hz
  constructor
  · exact subset_tsupport f₁ (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  · by_contra hn
    exact hz (by rw [TruncationData.truncation_apply, ite_eq_right hn, mul_zero])

/-- The central pushforward in the kernel gives exactly the unscaled group integral. -/
theorem truncatedKernel_eq_groupTruncation {ζ : Subgroup.center G →* Circle} {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hk : HasCompactSupport f₁)
    (he₁ : IsEquivariant (Subgroup.center G) ζ f₁) (he₂ : IsEquivariant (Subgroup.center G) ζ f₂)
    (T : ℝ) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    truncatedKernel ν ν (truncationData F) f₁ f₂ T = groupTruncation dg f₁ f₂ T := by
  have := secondCountable_group (F := F)
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  have : LocallyCompactSpace G := SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  dsimp only
  rw [truncatedKernel_map dg le_rfl h₁.measurable h₂.measurable he₁ he₂ _ _
    (continuous_truncation T).measurable (truncation_center T)]
  exact integral_prod_symm _ (integrable_groupDensity dg h₁ h₂ hk T) |>.symm.trans
    (integral_prod _ (integrable_groupDensity dg h₁ h₂ hk T))

end SLTwo
end Langlands.TraceFormula.Ordinary.LocalTrace
