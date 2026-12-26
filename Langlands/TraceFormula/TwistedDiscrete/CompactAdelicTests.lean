import Langlands.TraceFormula.TwistedDiscrete.HilbertSchmidtCount
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.Global.AdelicLocalizedConvolutionApproximation
import Langlands.Representation.Unitary.InvariantSubspaceDiscreteDecompositionProof
import Langlands.Representation.Unitary.TestFunctionOperators

/-! # Discreteness from compact adelic tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set Topology
open scoped CategoryTheory.MonObj CompactlySupported Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}
local notation "A" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)

/-- Compactness of test operators restricted on the right to a subspace. -/
def HasCompactAdelicTests (ρ : Representation ℂ A E) (V : Submodule ℂ E) : Prop :=
  ∀ f : CompactTest F G, ∃ T : V →L[ℂ] E, IsCompactOperator T ∧
    ∀ y : V, T y = ∫ g, f.val g • ρ g (y : E) ∂dg

/-- Left convolution by smooth tests approximates a continuous compactly supported
weight in the integral norm for the original Haar measure. -/
theorem exists_testConvolution_L1 {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (f : C_c(A, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : CompactTest F G, Integrable (Hecke.convolutionIntegral dg h.val f) dg ∧
      (∫ x, ‖Hecke.convolutionIntegral dg h.val f x - f x‖ ∂dg) < ε := by
  obtain ⟨V, hc, hv⟩ := exists_compact_mem_nhds (1 : A)
  let D := V * tsupport f ∪ tsupport f
  have hcD : IsCompact D := (hc.mul f.hasCompactSupport).union f.hasCompactSupport
  have hD := hcD.isClosed.measurableSet
  let m := (dg).real D
  have hm : 0 < m + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let δ := ε / (m + 1)
  have hd : 0 < δ := div_pos hε hm
  let u : C(A, ℂ) := ⟨fun x => f x⁻¹, f.continuous.comp continuous_inv⟩
  obtain ⟨h, hh, hV, hnear⟩ := exists_rightConvolution_approximation_in_nhds hs
    (fun _ : Fin 1 => u) hv hcD.inv hd
  let c := Hecke.convolutionIntegral dg h f
  have hle (x : A) : ‖c x - f x‖ ≤ D.indicator (fun _ => δ) x := by
    by_cases hx : x ∈ D
    · have heq : c x = rightConvolution F G h u x⁻¹ := by
        simp only [u, c, rightConvolution, ContinuousMap.coe_mk, Hecke.convolutionIntegral,
          mul_inv_rev, inv_inv]
      rw [indicator_of_mem hx, heq]
      simpa only [u, ContinuousMap.coe_mk, inv_inv] using hnear 0 x⁻¹ (by simpa using hx)
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))]
      have hz : c x = 0 := by
        apply integral_eq_zero_of_ae
        refine Eventually.of_forall fun a => ?_
        by_contra he
        obtain ⟨ha, hf⟩ := mul_ne_zero_iff.mp he
        exact hx (Or.inl ⟨a, hV a ha, a⁻¹ * x, subset_tsupport _ hf, by simp⟩)
      simp [hz]
  have hf : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hi : Integrable c dg := by
    have hprod : Integrable (fun z : A × A => h z.1 * f (z.1⁻¹ * z.2)) ((dg).prod dg) := by
      rw [← (measurePreserving_prod_mul dg dg).integrable_comp_emb
        (MeasurableEquiv.shearMulRight A).measurableEmbedding]
      simpa only [Function.comp_def, inv_mul_cancel_left] using
        (CompactTest.integrable (⟨h, hh⟩ : CompactTest F G)).mul_prod hf
    exact hprod.integral_prod_right
  refine ⟨⟨h, hh⟩, hi, ?_⟩
  have hind : Integrable (D.indicator (fun _ => δ)) dg :=
    (integrable_indicator_iff hD).mpr (integrableOn_const (hs := hcD.measure_lt_top.ne))
  apply lt_of_le_of_lt (integral_mono_ae (hi.sub hf).norm hind (Eventually.of_forall hle))
  rw [integral_indicator_const δ hD, smul_eq_mul]
  exact (mul_lt_mul_of_pos_right (lt_add_one m) hd).trans_eq (by
    change (m + 1) * (ε / (m + 1)) = ε
    rw [mul_comm, div_mul_cancel₀ _ hm.ne'])

variable {V : Submodule ℂ E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hc : ∀ x, Continuous fun g => ρ g x)
local notation "π₁" => boundedAction ρ hρ

/-- Extend compactness on a closed invariant subspace to all continuous compact weights. -/
theorem HasCompactAdelicTests.compact {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (h : HasCompactAdelicTests ρ V) (hV : IsClosed (V : Set E))
    (hv : ∀ g x, x ∈ V → ρ g x ∈ V) (f : C_c(A, ℂ)) (hf : Integrable f dg) :
    IsCompactOperator ((integratedOperator dg hρ (fun x => (hc x).aestronglyMeasurable) f hf).comp V.subtypeL) := by
  let π := π₁
  have hn := norm_boundedAction hρ
  have hmeas := aestronglyMeasurable_boundedAction dg hρ (fun x => (hc x).aestronglyMeasurable)
  let R (u : A → ℂ) (hu : Integrable u dg) := integratedIsometricAction dg π hn hmeas u hu
  change IsCompactOperator ((R f hf).comp V.subtypeL)
  have hmem (x : V) : R f hf x ∈ V := by
    refine TemperedComponent.integral_smul_mem_of_continuous V hV f.continuous.measurable
      (f := fun g => π g x) (hc x) (fun g => hv g x x.property) ?_
    exact isometricActionIntegrand_integrable dg π hn hmeas f hf x
  let T := ((R f hf).comp V.subtypeL).codRestrict V hmem
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨a, -, ha⟩ := exists_testConvolution_L1 hs f hε
  let c := Hecke.convolutionIntegral dg a.val f
  obtain ⟨hi, he⟩ := integratedActionConvolution A E dg π hn hmeas a.val f a.integrable hf
  obtain ⟨S, hS, hs'⟩ := h a
  have heq : (R c hi).comp V.subtypeL = S.comp T := by
    have he' : R c hi = (R a.val a.integrable).comp (R f hf) := he
    rw [he']
    ext x
    exact (hs' (T x)).symm
  refine ⟨(R c hi).comp V.subtypeL, heq.symm ▸ hS.comp_clm T, ?_⟩
  have hsub : R c hi - R f hf = R (fun g => c g - f g) (hi.sub hf) := by
    ext x
    change (∫ g, c g • π g x ∂dg) - (∫ g, f g • π g x ∂dg) =
      ∫ g, (c g - f g) • π g x ∂dg
    rw [← integral_sub (isometricActionIntegrand_integrable dg π hn hmeas c hi x)
      (isometricActionIntegrand_integrable dg π hn hmeas f hf x)]
    simp only [sub_smul]
  rw [dist_comm, dist_eq_norm, ← ContinuousLinearMap.sub_comp, hsub]
  exact lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) V.norm_subtypeL_le))
    ((integratedIsometricAction_norm_le dg π hn hmeas _ (hi.sub hf)).trans_lt ha)

include hρ hc in
/-- Compact smooth tests place the whole invariant subspace in the discrete part. -/
theorem HasCompactAdelicTests.le_discretePart {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (h : HasCompactAdelicTests ρ V) (hV : IsClosed (V : Set E))
    (hv : ∀ g x, x ∈ V → ρ g x ∈ V) : V ≤ discretePart ρ := by
  obtain ⟨B, hB, -, he, -⟩ := invariantSubspaceDiscreteDecomposition dg π₁
    (boundedAction_inner hρ) hc V hV hv (h.compact hρ hc hs hV hv)
  rw [← he]
  refine Submodule.topologicalClosure_minimal _ (sSup_le ?_) (Submodule.isClosed_topologicalClosure _)
  intro P hP
  obtain ⟨-, hn, hcl, hi, hir⟩ := hB P hP
  exact Langlands.Analysis.le_discretePart ρ ⟨hcl, hn, hi, hir⟩

include hρ hc in
/-- Hilbert–Schmidt smoothing leaves no continuous summand. -/
theorem HasHilbertSchmidtTests.discretePart_eq_top {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (h : HasHilbertSchmidtTests ρ) : discretePart ρ = ⊤ := by
  apply eq_top_iff.mpr
  refine HasCompactAdelicTests.le_discretePart hρ hc hs ?_ isClosed_univ
    (fun _ _ _ => Submodule.mem_top)
  intro f
  obtain ⟨T, ht, he⟩ := h f
  exact ⟨T.comp (⊤ : Submodule ℂ E).subtypeL, (hilbertSchmidtCompact _ _ T ht).comp_clm _,
    fun y => he y⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
