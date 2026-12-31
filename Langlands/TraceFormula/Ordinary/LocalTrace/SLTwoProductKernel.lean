import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoProductSchwartz
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSchwartzKernel

/-! # The kernel for arbitrary two-copy Cartan Schwartz tests -/

noncomputable section

open Matrix MeasureTheory

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Z" => Subgroup.center G
local notation "P" => π.ProductSchwartz ζ
local notation "νZ" => dg.map (QuotientGroup.mk (s := Z))
local notation "D" => SLTwo.truncationData F

omit [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)] in
theorem productKernel_equivariant (h : P) (x y : G) :
    IsEquivariant Z 1 (fun u => h (x * u,u * y)) := by
  intro z u
  have he := CentralSchwartz.isEquivariant h
    (⟨(z.val,z.val), z.property,z.property⟩ : (Z).prod Z) (x * u,u * y)
  have hc : x * (z.val * u) = z.val * (x * u) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property x, mul_assoc]
  have hz : prodCharacter ζ ζ⁻¹ (⟨(z.val,z.val), z.property,z.property⟩ : (Z).prod Z) = 1 := by
    change ζ z * (ζ z)⁻¹ = 1
    exact mul_inv_cancel _
  simp only [hz, Circle.coe_one, inv_one, one_mul, Prod.mk_mul_mk] at he
  simp only [hc, mul_assoc z.val u, MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul]
  exact he

/-- Kernel for a general product test, using the pushforward measure on the central quotient. -/
def productKernel (h : P) (x y : G) : ℂ :=
  ∫ q, onQuotient (fun u => h (x * u,u * y)) q ∂νZ

/-- Integral of the diagonal kernel against the cutoff on the central quotient. -/
def productTruncatedKernel (h : P) (T : ℝ) : ℂ :=
  ∫ q, onQuotient (fun y => π.productKernel dg h y y * (D).truncation T y) q ∂νZ

omit [BorelSpace (SpecialLinearGroup (Fin 2) F)] [dg.IsHaarMeasure] in
theorem productTruncatedKernel_tensor (f g : π.GroupSchwartz ζ) (T : ℝ) :
    π.productTruncatedKernel dg (π.schwartzTensor f g) T = truncatedKernel νZ νZ D f g T := rfl

theorem integrable_productKernel (h : P) (x y : G) :
    Integrable (onQuotient fun u => h (x * u,u * y)) νZ := by
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  have hm := π.continuous_productSchwartz h
  rw [integrable_onQuotient_map_iff dg (by fun_prop) (π.productKernel_equivariant h x y)]
  have hi := π.integrable_radial_of_marginals (μ := dg) dg (measurable_const_mul x)
    (measurable_mul_const y) (A := 1) (by simp)
    (fun _ => by rw [measure_preimage_mul, one_mul])
    (fun _ => by rw [measure_preimage_mul_right, one_mul])
  exact (hi.const_mul (π.productSeminorm 3 h)).mono' (by fun_prop)
    (ae_of_all _ fun u => π.norm_productSchwartz_le h 3 _ _)

theorem productKernel_diagonal (h : P) (y : G) :
    π.productKernel dg h y y = ∫ x, h (x,y⁻¹ * x * y) ∂dg := by
  have := secondCountable_group (F := F)
  have hm := π.continuous_productSchwartz h
  rw [productKernel, integral_onQuotient_map dg (by fun_prop) (π.productKernel_equivariant h y y)]
  conv_rhs => rw [← integral_mul_left_eq_self _ y]
  simp only [inv_mul_cancel_left]

/-- The order-three majorant for two marginals of the cutoff measure. -/
theorem integrable_productCutoff_radial (T : ℝ) :
    Integrable (fun z : G × G => π.radialDecay 3 z.1 * π.radialDecay 3 (z.2⁻¹ * z.1 * z.2))
      (cutoffMeasure dg T) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  let μ := dg.restrict ((D).truncationSet T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_truncationSet T).measure_lt_top.ne
  have hc : Measurable (fun z : G × G => z.2⁻¹ * z.1 * z.2) := by fun_prop
  refine π.integrable_radial_of_marginals (μ := dg.prod μ) dg measurable_fst hc
    (measure_ne_top μ Set.univ) ?_ ?_
  · intro n
    rw [Measure.prod_apply_symm ((π.isCompact_cartanBall n).measurableSet.preimage measurable_fst)]
    change (∫⁻ _ : G, dg (π.cartanBall n) ∂μ) ≤ _
    rw [lintegral_const, mul_comm]
  · intro n
    rw [Measure.prod_apply_symm ((π.isCompact_cartanBall n).measurableSet.preimage hc)]
    change (∫⁻ y : G, dg ((fun x => y⁻¹ * x) ⁻¹' ((fun x => x * y) ⁻¹' π.cartanBall n)) ∂μ) ≤ _
    simp only [measure_preimage_mul, measure_preimage_mul_right, lintegral_const, mul_comm, le_refl]

theorem continuousDensity_productCutoff (T : ℝ) :
    ContinuousDensity (cutoffMeasure dg T)
      (fun (h : P) (z : G × G) => h (z.1,z.2⁻¹ * z.1 * z.2) * 1) := by
  have := secondCountable_group (F := F)
  refine π.continuousDensity_product (r := 3) ?_ ?_
  · intro h
    have hc := π.continuous_productSchwartz h
    fun_prop
  · simpa only [norm_one, mul_one] using π.integrable_productCutoff_radial dg T

/-- Truncated kernel as a continuous linear functional on product tests. -/
def productCutoffIntegral (T : ℝ) : P →L[ℂ] ℂ :=
  π.productIntegral (π.continuousDensity_productCutoff dg T)

theorem productTruncatedKernel_integral (h : P) (T : ℝ) :
    Integrable (onQuotient fun y => π.productKernel dg h y y * (D).truncation T y) νZ ∧
    π.productTruncatedKernel dg h T = π.productCutoffIntegral dg T h := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have hc := π.continuous_productSchwartz h
  let k := fun p : G × G => h (p.1,p.2⁻¹ * p.1 * p.2) * (D).truncation T p.2
  have hk : k = (Set.univ ×ˢ (D).truncationSet T).indicator
      (fun z => h (z.1,z.2⁻¹ * z.1 * z.2) * 1) := by
    classical
    funext z
    simp [k, Set.indicator_apply, TruncationData.truncation_apply]
  have hs : MeasurableSet ((Set.univ : Set G) ×ˢ (D).truncationSet T) :=
    MeasurableSet.univ.prod (isCompact_truncationSet T).measurableSet
  have hi : Integrable k (dg.prod dg) := by
    rw [hk, integrable_indicator_iff hs, IntegrableOn, ← cutoffMeasure_eq]
    exact (π.continuousDensity_productCutoff dg T).integrable h
  let g := fun y => ∫ x, k (x,y) ∂dg
  have hg : Measurable g := by
    have ht := continuous_truncation (F := F) T
    have hp : Measurable (fun p : G × G => k (p.2,p.1)) := by unfold k; fun_prop
    exact (hp.stronglyMeasurable.integral_prod_right' (ν := dg)).measurable
  have hz : IsEquivariant Z 1 g := by
    intro z y
    simp only [g, k, MonoidHom.one_apply, Circle.coe_one, inv_one, one_mul, truncation_center]
    apply integral_congr_ae
    filter_upwards with x
    have he : (z.val * y)⁻¹ * x * (z.val * y) = y⁻¹ * x * y := by
      rw [_root_.mul_inv_rev, ← mul_assoc _ z.val y, mul_assoc _ x z.val,
        Subgroup.mem_center_iff.mp z.property x]
      group
    rw [he]
  have he : (fun y => π.productKernel dg h y y * (D).truncation T y) = g := by
    funext y
    rw [π.productKernel_diagonal]
    simp only [g,k,integral_mul_const]
  rw [productTruncatedKernel, he, integrable_onQuotient_map_iff dg hg hz,
    integral_onQuotient_map dg hg hz]
  refine ⟨hi.integral_prod_right, (integral_prod_symm k hi).symm.trans ?_⟩
  rw [hk, integral_indicator hs, ← cutoffMeasure_eq]
  rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
