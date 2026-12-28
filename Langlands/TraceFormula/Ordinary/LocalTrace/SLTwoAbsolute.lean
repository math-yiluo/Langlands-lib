import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitMeasurable
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoUnfolding

/-! # Product integrability from ordinary orbital estimates on absolute values -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Filter
open scoped ENNReal

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- The absolute value as a complex test with trivial central character. -/
def normTest {H : Type*} (f : H → ℂ) (x : H) : ℂ := ‖f x‖

theorem normTest_properties {H : Type*} [Group H] [TopologicalSpace H]
    {Z : Subgroup H} {ζ : Z →* Circle} {f : H → ℂ} (hl : IsLocallyConstant f)
    (hk : HasCompactSupport f) (he : IsEquivariant Z ζ f) :
    IsLocallyConstant (normTest f) ∧ HasCompactSupport (normTest f) ∧
      IsEquivariant Z 1 (normTest f) := by
  refine ⟨hl.comp (fun z => (‖z‖ : ℂ)), hk.comp_left (g := fun z => (‖z‖ : ℂ)) (by simp), ?_⟩
  intro z x
  simp [normTest, he.norm_apply]

private theorem integrable_prod_of_complex_norm {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [SFinite ν]
    {f : A × B → ℂ} (hm : Measurable f) {a : A → ℂ} (ha : Integrable a μ)
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => (‖f (x,y)‖ : ℂ)) ν ∧
      (∫ y, (‖f (x,y)‖ : ℂ) ∂ν) = a x) : Integrable f (μ.prod ν) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [hi] with x hx
    have hm' : Measurable (fun y => f (x,y)) := hm.comp (measurable_const.prodMk measurable_id)
    exact (integrable_norm_iff hm'.aestronglyMeasurable).mp (Integrable.iff_ofReal.mpr hx.1)
  · apply (Integrable.iff_ofReal (𝕜 := ℂ)).mpr
    apply ha.congr
    filter_upwards [hi] with x hx
    exact hx.2.symm.trans integral_complex_ofReal

variable {F : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [IsUltrametricDist F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

omit [IsUltrametricDist F] in
theorem measurableSet_ellipticSet : MeasurableSet (ellipticSet F) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let S := {z : G × F | z.2 ^ 2 - Matrix.trace z.1.val * z.2 + 1 = 0}
  have hc : IsClosed S := by
    apply isClosed_eq _ continuous_const
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    fun_prop
  have he : ellipticSet F = (Prod.fst '' S)ᶜ := by
    ext x
    simp [ellipticSet, S]
  have hs := isSigmaCompact_univ.of_isClosed_subset hc (Set.subset_univ S)
  obtain ⟨K, hK, h⟩ := hs.image continuous_fst
  rw [he, ← h]
  exact (MeasurableSet.iUnion (fun i => (hK i).measurableSet)).compl

variable (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

omit [IsUltrametricDist F] in
theorem integrable_ellipticDensity {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hi : ∀ x ∈ ellipticSet F, Integrable (fun y => conj (normTest f₂ (y⁻¹ * x * y))) dg)
    (he : IntegrableOn (fun x => normTest f₁ x *
      ∫ y, conj (normTest f₂ (y⁻¹ * x * y)) ∂dg) (ellipticSet F) dg) :
    Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have hm : Continuous (ellipticDensity f₁ f₂) := by unfold ellipticDensity; fun_prop
  apply integrable_prod_of_complex_norm hm.measurable he
  filter_upwards [ae_restrict_mem measurableSet_ellipticSet] with x hx
  have h : (fun y => (‖ellipticDensity f₁ f₂ (x,y)‖ : ℂ)) =
      fun y => normTest f₁ x * conj (normTest f₂ (y⁻¹ * x * y)) := by
    funext y
    simp [ellipticDensity, normTest]
  rw [h, integral_const_mul]
  exact ⟨(hi x hx).const_mul _, rfl⟩

omit [BorelSpace G] [IsUltrametricDist F] in
private theorem integrable_split_of_norm [SigmaFinite dq]
    {ψ : diagonal F × Q × Q → ℂ} (hm : Measurable ψ) (k : diagonal F → Q × Q → ℂ)
    (hψ : ∀ γ p, (‖ψ (γ,p)‖ : ℂ) = (normalizedAbs F (discriminant F γ) : ℂ) * k γ p)
    (hi : ∀ γ : diagonal F, discriminant F γ ≠ 0 → Integrable (k γ) (dq.prod dq))
    (ho : Integrable (fun γ : diagonal F => (normalizedAbs F (discriminant F γ) : ℂ) *
      ∫ x, ∫ y, k γ (x,y) ∂dq ∂dq) dt) : Integrable ψ (dt.prod (dq.prod dq)) := by
  apply integrable_prod_of_complex_norm hm ho
  filter_upwards with γ
  simp_rw [hψ]
  by_cases h : discriminant F γ = 0
  · simp [h, normalizedAbs]
  rw [integral_const_mul, integral_prod _ (hi γ h)]
  exact ⟨(hi γ h).const_mul _, rfl⟩

omit [MeasurableSpace G] [BorelSpace G] [IsUltrametricDist F] in
theorem normalizedAbs_nonneg (x : F) : 0 ≤ normalizedAbs F x := by
  unfold normalizedAbs
  split
  · exact le_rfl
  · exact NNReal.coe_nonneg _

theorem integrable_splitDensity [SigmaFinite dq] {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hi : ∀ γ : diagonal F, discriminant F γ ≠ 0 →
      Integrable (orbitalDensity (normTest f₁) (normTest f₂) γ) (dq.prod dq))
    (ho : Integrable (orbitalProduct F dq (normTest f₁) (normTest f₂)) dt) :
    Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)) := by
  apply integrable_split_of_norm dt dq (measurable_splitDensity h₁ h₂) _ _ hi ho
  intro γ p
  simp [splitDensity, orbitalDensity, normTest, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (normalizedAbs_nonneg _)]

theorem integrable_splitDensity_mul [SigmaFinite dq] {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hi : ∀ γ : diagonal F, discriminant F γ ≠ 0 →
      Integrable (volumeDensity (ENNReal.ofReal ℓ⁻¹ • volume) (normTest f₁) (normTest f₂) γ)
        (dq.prod dq))
    (ho : Integrable (volumeOrbital F (ENNReal.ofReal ℓ⁻¹ • volume) dq
      (normTest f₁) (normTest f₂)) dt) :
    Integrable (fun z => splitDensity f₁ f₂ z *
      (orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume)) z.2 : ℂ))
      (dt.prod (dq.prod dq)) := by
  apply integrable_split_of_norm dt dq (measurable_splitDensity_mul h₁ h₂ hℓ) _ _ hi ho
  intro γ p
  simp [splitDensity, volumeDensity, orbitalWeight, orbitalDensity, normTest, volumeWeight,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normalizedAbs_nonneg _),
    abs_of_nonneg ENNReal.toReal_nonneg, mul_assoc]

/-- The three product integrals used by the geometric expansion follow from orbital
convergence for all central characters, applied at the trivial character. -/
theorem integrable_densities_of_convergence [CharZero F] [dt.IsHaarMeasure]
    (hc : SLTwoConvergenceStatement.{u}) (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hw : IsWeilQuotient F dg dt dq) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    {ζ : Subgroup.center G →* Circle} {f₁ f₂ : G → ℂ}
    (hl₁ : IsLocallyConstant f₁) (hk₁ : HasCompactSupport f₁)
    (he₁ : IsEquivariant (Subgroup.center G) ζ f₁)
    (hl₂ : IsLocallyConstant f₂) (hk₂ : HasCompactSupport f₂)
    (he₂ : IsEquivariant (Subgroup.center G) ζ f₂) :
    SigmaFinite dq ∧
    Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg) ∧
    Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)) ∧
    Integrable (fun z => splitDensity f₁ f₂ z *
      (orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume)) z.2 : ℂ))
      (dt.prod (dq.prod dq)) := by
  obtain ⟨hl₁', hk₁', he₁'⟩ := normTest_properties hl₁ hk₁ he₁
  obtain ⟨hl₂', hk₂', he₂'⟩ := normTest_properties hl₂ hk₂ he₂
  obtain ⟨hσ, _, hi, ho, _, hv, hin, he⟩ :=
    hc dg dt dq 1 (normTest f₁) (normTest f₂) ℓ ht hw hℓ hΛ hl₁' hk₁' he₁' hl₂' hk₂' he₂'
  exact ⟨hσ, integrable_ellipticDensity dg hl₁.continuous hl₂.continuous hin he,
    integrable_splitDensity dt dq hl₁.continuous hl₂.continuous (fun γ h => (hi γ h).1) ho,
    integrable_splitDensity_mul dt dq hl₁.continuous hl₂.continuous hℓ
      (fun γ h => (hi γ h).2.2) hv⟩

/-- Reduction of the preliminary geometric formula to the ordinary Weyl formula,
orbital convergence and uniqueness of the truncation constant. -/
theorem geometricExpansion_of_weyl (hu : UniqueConstantTermStatement.{0,0})
    (hc : SLTwoConvergenceStatement.{u})
    (hW : ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
        [LocallyCompactSpace K] [CharZero K] [MeasurableSpace (SpecialLinearGroup (Fin 2) K)]
        [BorelSpace (SpecialLinearGroup (Fin 2) K)]
        (μ : Measure (SpecialLinearGroup (Fin 2) K)) [μ.IsHaarMeasure]
        (ν : Measure (diagonal K)) [ν.IsHaarMeasure]
        (ρ : Measure (SpecialLinearGroup (Fin 2) K ⧸ diagonal K)),
      ν {t | ‖t.val.val 0 0‖ = 1} = 1 → IsWeilQuotient K μ ν ρ → SigmaFinite ρ →
        IsWeylIntegral μ ν ρ) :
    SLTwoGeometricExpansionStatement.{u} := by
  intro K _ _ _ _ _ _ μ _ ν _ ρ ζ f₁ f₂ δ ht hw hl₁ hk₁ he₁ hl₂ hk₂ he₂ hδ hδ'
  obtain ⟨π⟩ := nonempty_uniformizer K
  have hΛ : lattice K = AddSubgroup.zmultiples π.step := π.generates
  obtain ⟨hσ, he, hf, hv⟩ := integrable_densities_of_convergence μ ν ρ hc ht hw
    π.step_pos hΛ hl₁ hk₁ he₁ hl₂ hk₂ he₂
  let : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  let : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology (diagonal K) :=
    (diagonalEquiv (F := K)).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (diagonal K) :=
    (diagonalEquiv (F := K)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  exact geometricSide_of_weyl μ ν ρ hw (hW μ ν ρ ht hw hσ) ht π.step_pos hΛ
    (uniqueConstantTerm_lattice hu π.step_pos hΛ) hl₁.continuous hl₂.continuous hk₁ he₁ he₂
    he hf hv hδ hδ'

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
