import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeil

/-! # Integrability of the central kernel and its truncated diagonal -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {H : Type*} [Group H] [MeasurableSpace H] {Z : Subgroup H} [Z.Normal]
  (μ : Measure H)

/-- An invariant measurable function is integrable for the central pushforward exactly
when it is integrable on the group. -/
theorem integrable_onQuotient_map_iff {f : H → ℂ} (hf : Measurable f) (hi : IsEquivariant Z 1 f) :
    Integrable (onQuotient f : H ⧸ Z → ℂ) (μ.map QuotientGroup.mk) ↔ Integrable f μ := by
  have he : (onQuotient f : H ⧸ Z → ℂ) ∘ QuotientGroup.mk = f := funext (onQuotient_mk hi)
  have hm : Measurable (onQuotient f : H ⧸ Z → ℂ) := by
    rw [QuotientGroup.measurable_from_quotient, he]
    exact hf
  rw [integrable_map_measure hm.aestronglyMeasurable QuotientGroup.measurable_coe.aemeasurable, he]

variable {ζ : Z →* Circle} {f₁ f₂ : H → ℂ}

/-- Integrability for each pair of kernel variables requires compact support of only
one of the two equivariant tests. -/
theorem integrable_kernelIntegrand_map [TopologicalSpace H] [IsTopologicalGroup H]
    [BorelSpace H] [IsFiniteMeasureOnCompacts μ] (hZ : Z ≤ Subgroup.center H)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hk : HasCompactSupport f₁)
    (he₁ : IsEquivariant Z ζ f₁) (he₂ : IsEquivariant Z ζ f₂) (x y : H) :
    Integrable (onQuotient (fun u => f₁ (x * u) * conj (f₂ (u * y))) : H ⧸ Z → ℂ)
      (μ.map QuotientGroup.mk) := by
  have hc : Continuous (fun u => f₁ (x * u) * conj (f₂ (u * y))) := by fun_prop
  rw [integrable_onQuotient_map_iff μ hc.measurable (isEquivariant_kernelIntegrand hZ he₁ he₂ x y)]
  exact hc.integrable_of_hasCompactSupport ((hk.comp_homeomorph (Homeomorph.mulLeft x)).mul_right)

/-- The truncated diagonal after translation of the integration variable. -/
def diagonalDensity (f₁ f₂ u : H → ℂ) (y : H) : ℂ :=
  ∫ x, f₁ x * conj (f₂ (y⁻¹ * x * y)) * u y ∂μ

variable [MeasurableMul₂ H] [MeasurableInv H] [μ.IsMulLeftInvariant] [SigmaFinite μ]

theorem integrable_kernel_diagonal_map (hZ : Z ≤ Subgroup.center H)
    (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (he₁ : IsEquivariant Z ζ f₁) (he₂ : IsEquivariant Z ζ f₂)
    {u : H → ℂ} (hm : Measurable u) (hc : ∀ (z : Z) y, u (z.val * y) = u y)
    (hi : Integrable (fun p : H × H => f₁ p.1 * conj (f₂ (p.2⁻¹ * p.1 * p.2)) * u p.2)
      (μ.prod μ)) :
    let ν : Measure (H ⧸ Z) := μ.map QuotientGroup.mk
    Integrable (onQuotient fun y => kernel ν f₁ f₂ y y * u y) ν := by
  have hg : Measurable (diagonalDensity μ f₁ f₂ u) := by
    have hp : Measurable (fun p : H × H => f₁ p.2 * conj (f₂ (p.1⁻¹ * p.2 * p.1)) * u p.1) := by
      fun_prop
    exact (hp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hz : IsEquivariant Z 1 (diagonalDensity μ f₁ f₂ u) := by
    intro z y
    simp only [diagonalDensity, MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul, hc]
    apply integral_congr_ae
    filter_upwards with x
    have hzx := Subgroup.mem_center_iff.mp (hZ z.property) x
    have he : (z.val * y)⁻¹ * x * (z.val * y) = y⁻¹ * x * y := by
      rw [_root_.mul_inv_rev, ← mul_assoc _ z.val y, mul_assoc _ x z.val, hzx]
      group
    rw [he]
  have he : (fun y => kernel (μ.map (QuotientGroup.mk (s := Z))) f₁ f₂ y y * u y) =
      diagonalDensity μ f₁ f₂ u := by
    funext y
    rw [kernel_diagonal_map μ hZ h₁ h₂ he₁ he₂, diagonalDensity, integral_mul_const]
  dsimp only
  rw [he, integrable_onQuotient_map_iff μ hg hz]
  exact hi.integral_prod_right

namespace SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- Both integrability clauses for the central quotient, before taking any limit. -/
theorem integrable_kernel_and_diagonal {η : Subgroup.center G →* Circle} {a b : G → ℂ}
    (h₁ : Continuous a) (h₂ : Continuous b) (hk : HasCompactSupport a)
    (he₁ : IsEquivariant (Subgroup.center G) η a) (he₂ : IsEquivariant (Subgroup.center G) η b) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    (∀ x y : G, Integrable (onQuotient fun u => a (x * u) * conj (b (u * y))) ν) ∧
    ∀ T : ℝ, Integrable
      (onQuotient fun x => kernel ν a b x x * (truncationData F).truncation T x) ν := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  refine ⟨integrable_kernelIntegrand_map dg le_rfl h₁ h₂ hk he₁ he₂, fun T => ?_⟩
  exact integrable_kernel_diagonal_map dg le_rfl h₁.measurable h₂.measurable he₁ he₂
    (continuous_truncation T).measurable (truncation_center T) (integrable_groupDensity dg h₁ h₂ hk T)

end SLTwo
end Langlands.TraceFormula.Ordinary.LocalTrace
