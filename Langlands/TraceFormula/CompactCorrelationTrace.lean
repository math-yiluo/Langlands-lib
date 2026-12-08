import Langlands.Analysis.Local.QuotientProductFactor
import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.MeasureTheory.Function.L2Space

/-! # Positive traces from compact averages of autocorrelations -/

noncomputable section

open MeasureTheory Topology ComplexConjugate
open scoped CompactlySupported InnerProductSpace

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration

universe uG uP uV uI

set_option autoImplicit false

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {P : Type uP} [TopologicalSpace P] [T2Space P]

private def correlationKernel (F : C_c(P × G, ℂ)) : C_c((P × G) × G, ℂ) := by
  let e : (P × G) × G ≃ₜ (P × G) × G :=
    { toFun := fun z => (z.1, z.1.2 * z.2)
      invFun := fun z => (z.1, z.1.2⁻¹ * z.2)
      left_inv := fun z => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun z => Prod.ext rfl (mul_inv_cancel_left _ _)
      continuous_toFun := continuous_fst.prodMk ((continuous_snd.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((continuous_snd.comp continuous_fst).inv.mul continuous_snd) }
  let f : (P × G) × G → ℂ := fun z => conj (F z.1) * F (z.1.1, z.2)
  have hf : Continuous f := (Complex.continuous_conj.comp (F.continuous.comp continuous_fst)).mul
    (F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (F.hasCompactSupport.prod (F.hasCompactSupport.image continuous_snd)) ?_
    intro z hz
    have h := mul_ne_zero_iff.mp hz
    refine ⟨subset_tsupport _ (fun h₀ => h.1 (by simp [h₀])), ?_⟩
    exact ⟨(z.1.1, z.2), subset_tsupport _ h.2, rfl⟩
  exact ⟨⟨f ∘ e, hf.comp e.continuous⟩, hfs.comp_isClosedEmbedding e.isClosedEmbedding⟩

variable [MeasurableSpace P] [BorelSpace P] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure]
  (ν : Measure P) [IsFiniteMeasureOnCompacts ν]

/-- The compact test obtained by averaging the autocorrelations of a compact family. -/
def compactAverageCorrelation (F : C_c(P × G, ℂ)) : C_c(G, ℂ) :=
  compactIntegralFullFactor (P × G) (ν.prod μ) (correlationKernel F)

@[simp] theorem compactAverageCorrelation_apply (F : C_c(P × G, ℂ)) (g : G) :
    compactAverageCorrelation μ ν F g = ∫ z : P × G, conj (F z) * F (z.1, z.2 * g) ∂ν.prod μ := rfl

private theorem compactAverageCorrelation_integrable (F : C_c(P × G, ℂ)) :
    Integrable (compactAverageCorrelation μ ν F) μ :=
  (compactAverageCorrelation μ ν F).continuous.integrable_of_hasCompactSupport
    (compactAverageCorrelation μ ν F).hasCompactSupport

variable {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : G →* (V →L[ℂ] V)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hπ : ∀ x : V, Continuous (fun g => π g x)) (F : C_c(P × G, ℂ))

set_option hygiene false in local notation "T" =>
  integratedIsometricAction μ π hn (fun x => (hπ x).aestronglyMeasurable)
    (compactAverageCorrelation μ ν F) (compactAverageCorrelation_integrable μ ν F)
set_option hygiene false in local notation "W" =>
  (fun (x : V) (p : P) => ∫ g, F (p, g) • π g x ∂μ)

omit [T2Space G] [T2Space P] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology G] [CompleteSpace V] in
include hπ in
private theorem orbitKernel_integrable (p : P) (x : V) : Integrable (fun g => F (p, g) • π g x) μ := by
  have hCont : Continuous (fun g => F (p, g) • π g x) :=
    (F.continuous.comp (continuous_const.prodMk continuous_id)).smul (hπ x)
  refine hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (F.hasCompactSupport.image continuous_snd) ?_)
  intro g hg
  exact ⟨(p, g), subset_tsupport _ (fun h => hg (by simp [h])), rfl⟩

omit [IsTopologicalGroup G] [T2Space G] [T2Space P] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology G] [CompleteSpace V] in
include hπ in
private theorem continuous_integratedCorrelationVector (x : V) : Continuous (W x) := by
  have hCont : Continuous (fun z : P × G => F z • π z.2 x) :=
    F.continuous.smul ((hπ x).comp continuous_snd)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (μ := μ) (f := fun p g => F (p, g) • π g x)
    (F.hasCompactSupport.image continuous_snd) hCont.continuousOn
  intro p g _ hg
  have hz : F (p, g) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hg ⟨(p, g), h, rfl⟩)
  simp [hz]

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace P] [BorelSpace P] [BorelSpace G]
  [SecondCountableTopology G] [μ.IsHaarMeasure] [CompleteSpace V] in
private theorem integratedCorrelationVector_hasCompactSupport (x : V) : HasCompactSupport (W x) := by
  refine HasCompactSupport.of_support_subset_isCompact (F.hasCompactSupport.image continuous_fst) ?_
  intro p hp
  by_contra h
  have hz (g : G) : F (p, g) = 0 := image_eq_zero_of_notMem_tsupport (fun hg => h ⟨(p, g), hg, rfl⟩)
  exact hp (by simp [hz])

set_option maxHeartbeats 3200000 in
/-- The quadratic form of an integrated average of correlations is the integral
of the squared norms of the integrated vectors in the family. -/
theorem inner_integratedCompactAverageCorrelation [SFinite μ] [SFinite ν] (x : V) :
    ⟪x, T x⟫_ℂ = ((∫ p, ‖W x p‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  let v (z : P × G) := F z • π z.2 x
  let f (z : (P × G) × G) := correlationKernel F z * ⟪x, π z.2 x⟫_ℂ
  have hfc : Continuous f := (correlationKernel F).continuous.mul
    (continuous_const.inner ((hπ x).comp continuous_snd))
  have hf : Integrable f ((ν.prod μ).prod μ) :=
    hfc.integrable_of_hasCompactSupport (correlationKernel F).hasCompactSupport.mul_right
  have hx := isometricActionIntegrand_integrable μ π hn (fun x => (hπ x).aestronglyMeasurable)
    (compactAverageCorrelation μ ν F) (compactAverageCorrelation_integrable μ ν F) x
  have hA : ⟪x, T x⟫_ℂ = ∫ m, ∫ z, f (z, m) ∂ν.prod μ ∂μ := by
    rw [integratedIsometricAction_apply, ← integral_inner hx]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro m
    change ⟪x, compactAverageCorrelation μ ν F m • π m x⟫_ℂ = _
    rw [inner_smul_right, compactAverageCorrelation_apply, ← integral_mul_const]
    rfl
  have hB (z : P × G) : (∫ m, f (z, m) ∂μ) = ⟪v z, W x z.1⟫_ℂ := by
    have he (m : G) : f (z, m) = ⟪v z, v (z.1, z.2 * m)⟫_ℂ := by
      change conj (F z) * F (z.1, z.2 * m) * ⟪x, π m x⟫_ℂ = _
      have hunit := ((LinearMap.norm_map_iff_inner_map_map (π z.2)).mp (hn z.2)) x (π m x)
      simp only [v, inner_smul_left, inner_smul_right, map_mul, mul_apply_eq_comp, hunit]
      ring
    simp only [he]
    rw [integral_mul_left_eq_self (μ := μ) (fun g => ⟪v z, v (z.1, g)⟫_ℂ) z.2]
    exact integral_inner (orbitKernel_integrable μ π hπ F z.1 x) _
  have hi : Integrable (fun z : P × G => ⟪v z, W x z.1⟫_ℂ) (ν.prod μ) :=
    hf.integral_prod_left.congr (Filter.Eventually.of_forall hB)
  rw [hA, ← integral_prod_symm f hf, integral_prod f hf]
  simp only [hB]
  rw [integral_prod _ hi]
  calc
    _ = ∫ p, ((‖W x p‖ ^ 2 : ℝ) : ℂ) ∂ν := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      have hint := orbitKernel_integrable μ π hπ F p x
      change (∫ g, ⟪v (p, g), W x p⟫_ℂ ∂μ) = _
      calc
        _ = conj (∫ g, ⟪W x p, v (p, g)⟫_ℂ ∂μ) := by
          rw [← integral_conj]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (inner_conj_symm _ _).symm)
        _ = _ := by
          change conj (∫ g, ⟪W x p, F (p, g) • π g x⟫_ℂ ∂μ) = ((‖W x p‖ ^ 2 : ℝ) : ℂ)
          rw [integral_inner hint, inner_self_eq_norm_sq_to_K]
          change conj ((‖W x p‖ : ℂ) ^ 2) = ((‖W x p‖ ^ 2 : ℝ) : ℂ)
          rw [map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
    _ = _ := integral_ofReal

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [CompleteSpace V] in
include hπ in
private theorem integral_correlationNorm_pos [ν.IsOpenPosMeasure] (x : V) (p : P)
    (h : W x p ≠ 0) : 0 < ∫ q, ‖W x q‖ ^ 2 ∂ν := by
  have hC := (continuous_integratedCorrelationVector μ π hπ F x).norm.pow 2
  have hS : HasCompactSupport (fun q => ‖W x q‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (integratedCorrelationVector_hasCompactSupport μ π F x) ?_
    intro q hq
    apply subset_tsupport (W x)
    intro hz
    exact hq (by change ‖W x q‖ ^ 2 = 0; simp [hz])
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) hC hS
    (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

/-- In a trace-class integrated average of compact correlations, detecting one
Hilbert basis vector at a single parameter gives positive real trace. -/
def CompactCorrelationTraceStatement [SFinite μ] [SFinite ν] [ν.IsOpenPosMeasure] : Prop :=
  IsTraceClass T → ∀ {I : Type uI} (b : HilbertBasis I ℂ V) (i : I) (p : P),
    W (b i) p ≠ 0 → ∃ t : ℝ, 0 < t ∧ operatorTrace T = (t : ℂ)

set_option maxHeartbeats 2500000 in
theorem compactCorrelationTrace [SFinite μ] [SFinite ν] [ν.IsOpenPosMeasure] :
    CompactCorrelationTraceStatement.{uG,uP,uV,uI} μ ν π hn hπ F := by
  intro hT I b i p hp
  let a (j : I) : ℝ := ∫ q, ‖W (b j) q‖ ^ 2 ∂ν
  have ha (j : I) : 0 ≤ a j := integral_nonneg (fun _ => sq_nonneg _)
  have hi : 0 < a i := integral_correlationNorm_pos μ ν π hπ F (b i) p hp
  have hbasis := operatorTraceBasis V T I b hT
  have hd (j : I) : ⟪b j, T (b j)⟫_ℂ = (a j : ℂ) :=
    inner_integratedCompactAverageCorrelation μ ν π hn hπ F (b j)
  have hsum : Summable a := by
    refine hbasis.1.congr fun j => ?_
    rw [hd, Complex.norm_real, Real.norm_of_nonneg (ha j)]
  refine ⟨∑' j, a j, hsum.tsum_pos ha i hi, ?_⟩
  rw [hbasis.2, traceIn, Complex.ofReal_tsum]
  exact tsum_congr hd

end Langlands.TraceFormula
