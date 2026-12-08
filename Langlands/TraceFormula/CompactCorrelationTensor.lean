import Langlands.TraceFormula.CompactCorrelationTrace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Finite tensors of compact correlation kernels -/

noncomputable section

open MeasureTheory ComplexConjugate
open scoped CompactlySupported BigOperators

namespace Langlands.TraceFormula

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {P H : ι → Type*}
  [∀ i, TopologicalSpace (P i)] [∀ i, TopologicalSpace (H i)] [∀ i, Group (H i)]
  [∀ i, T2Space (P i)] [∀ i, T2Space (H i)]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- Multiply the kernels in product group coordinates, with independent parameters
in the finite product of the parameter spaces. -/
def compactCorrelationTensor (e : G ≃ₜ* ∀ i, H i) (F : ∀ i, C_c(P i × H i, ℂ)) :
    C_c((∀ i, P i) × G, ℂ) := by
  let f (z : ∀ i, P i × H i) : ℂ := ∏ i, F i (z i)
  have hc : Continuous f :=
    continuous_finsetProd _ fun i _ => (F i).continuous.comp (continuous_apply i)
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun i => (F i).hasCompactSupport) ?_
    intro x hx
    exact Set.mem_univ_pi.mpr fun i => subset_tsupport _
      (fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  let d : (∀ i, P i) × G ≃ₜ (∀ i, P i × H i) :=
    { toFun := fun z i => (z.1 i, e z.2 i)
      invFun := fun z => (fun i => (z i).1, e.symm (fun i => (z i).2))
      left_inv := fun z => Prod.ext rfl (e.symm_apply_apply _)
      right_inv := fun z => by
        have he := e.apply_symm_apply (fun i => (z i).2)
        exact funext fun i => Prod.ext rfl (congrFun he i)
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp (e.continuous.comp continuous_snd))
      continuous_invFun :=
        (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
          (e.symm.continuous.comp (continuous_pi fun i => continuous_snd.comp (continuous_apply i))) }
  exact ⟨⟨f ∘ d, hc.comp d.continuous⟩, hs.comp_homeomorph d⟩

@[simp] theorem compactCorrelationTensor_apply (e : G ≃ₜ* ∀ i, H i)
    (F : ∀ i, C_c(P i × H i, ℂ)) (p : ∀ i, P i) (g : G) :
    compactCorrelationTensor e F (p, g) = ∏ i, F i (p i, e g i) := rfl

private theorem integrable_correlationSlice {X Y : Type*} [Group Y] [TopologicalSpace X]
    [TopologicalSpace Y] [ContinuousMul Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace (X × Y)] (ρ : Measure (X × Y))
    [IsFiniteMeasureOnCompacts ρ] (F : C_c(X × Y, ℂ)) (t : Y) :
    Integrable (fun z : X × Y => conj (F z) * F (z.1, z.2 * t)) ρ := by
  have hc := (Complex.continuous_conj.comp F.continuous).mul
    (F.continuous.comp (continuous_fst.prodMk (continuous_snd.mul_const t)))
  exact hc.integrable_of_hasCompactSupport
    (F.hasCompactSupport.comp_left (g := conj) (map_zero _)).mul_right

variable [∀ i, IsTopologicalGroup (H i)]
  [∀ i, SecondCountableTopology (P i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, MeasurableSpace (P i)] [∀ i, MeasurableSpace (H i)]
  [∀ i, BorelSpace (P i)] [∀ i, BorelSpace (H i)]
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The product of averaged correlations equals the averaged correlation of the
tensor kernel up to a common positive scalar for any Haar normalization on the
group, with the parameter measure given by the product. -/
def CompactCorrelationTensorStatement [LocallyCompactSpace G] (e : G ≃ₜ* ∀ i, H i)
    (ν : ∀ i, Measure (P i)) [∀ i, IsFiniteMeasureOnCompacts (ν i)] [∀ i, SigmaFinite (ν i)]
    (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, SigmaFinite (μ i)]
    (η : Measure G) [η.IsHaarMeasure] (F : ∀ i, C_c(P i × H i, ℂ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ x : G, (∏ i, compactAverageCorrelation (μ i) (ν i) (F i) (e x i)) =
      (c : ℂ) * compactAverageCorrelation η (Measure.pi ν) (compactCorrelationTensor e F) x

set_option maxHeartbeats 2400000 in
theorem compactCorrelationTensor_formula [LocallyCompactSpace G] (e : G ≃ₜ* ∀ i, H i)
    (ν : ∀ i, Measure (P i)) [∀ i, IsFiniteMeasureOnCompacts (ν i)] [∀ i, SigmaFinite (ν i)]
    (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, SigmaFinite (μ i)]
    (η : Measure G) [η.IsHaarMeasure] (F : ∀ i, C_c(P i × H i, ℂ)) :
    CompactCorrelationTensorStatement e ν μ η F := by
  let μ' := (Measure.pi μ).map e.symm
  let : μ'.IsHaarMeasure := e.symm.isHaarMeasure_map (Measure.pi μ)
  let c := Measure.haarScalarFactor μ' η
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure μ' η
  have hμ' : μ' = c • η := Measure.isMulLeftInvariant_eq_smul μ' η
  refine ⟨(c : ℝ), hc, ?_⟩
  intro x
  let A := compactCorrelationTensor e F
  let a := fun z : (∀ i, P i) × G => conj (A z) * A (z.1, z.2 * x)
  let g (i : ι) (z : P i × H i) := conj (F i z) * F i (z.1, z.2 * e x i)
  have hProd (p : ∀ i, P i) (y : ∀ i, H i) :
      a (p, e.symm y) = ∏ i, g i (p i, y i) := by
    simp only [a, A, compactCorrelationTensor_apply, map_prod, map_mul,
      ContinuousMulEquiv.apply_symm_apply, Pi.mul_apply, Finset.prod_mul_distrib, g]
  let E := e.symm.toHomeomorph.toMeasurableEquiv
  let D := (MeasurableEquiv.refl (∀ i, P i)).prodCongr E
  have hE : MeasurePreserving E (Measure.pi μ) μ' := ⟨E.measurable, rfl⟩
  have hD : MeasurePreserving D ((Measure.pi ν).prod (Measure.pi μ))
      ((Measure.pi ν).prod μ') := (MeasurePreserving.id _).prod hE
  have hInt : Integrable a ((Measure.pi ν).prod μ') :=
    integrable_correlationSlice _ A x
  calc
    (∏ i, compactAverageCorrelation (μ i) (ν i) (F i) (e x i))
        = ∏ i, ∫ p, ∫ y, g i (p, y) ∂μ i ∂ν i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          exact integral_prod _ (integrable_correlationSlice _ (F i) (e x i))
    _ = ∫ p, ∫ y, ∏ i, g i (p i, y i) ∂Measure.pi μ ∂Measure.pi ν := by
          rw [← integral_fintype_prod_eq_prod (fun i p => ∫ y, g i (p, y) ∂μ i)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
            (integral_fintype_prod_eq_prod (fun i y => g i (p i, y))).symm)
    _ = ∫ z, a z ∂(Measure.pi ν).prod μ' := by
          rw [← hD.integral_comp', integral_prod]
          · simp_rw [← hProd]
            rfl
          · exact hD.integrable_comp_of_integrable hInt
    _ = (c : ℂ) * compactAverageCorrelation η (Measure.pi ν) A x := by
          rw [compactAverageCorrelation_apply, hμ', Measure.prod_smul_right]
          change (∫ z, a z ∂(c : ENNReal) • (Measure.pi ν).prod η) = _
          rw [integral_smul_measure]
          rfl

end Langlands.TraceFormula
