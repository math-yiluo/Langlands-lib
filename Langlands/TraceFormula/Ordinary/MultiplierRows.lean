import Langlands.TraceFormula.Ordinary.MultiplierInterpolation
import Langlands.Analysis.TraceNormBoundsProof

/-! # Sobolev factors and multipliers in truncated spectral integrals -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.GroupScheme.RealTorusSpace
open Langlands.Stabilization.Ordinary.Spectral.Multiplier
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.GlobalInput.Spectrum

attribute [local instance] affineHom affine finiteType

variable {F : Type} [Field F] [NumberField F] {B : GlobalInput F} (P : B.Spectrum)

/-- The two factors after insertion of the inverse Sobolev operator. The axis
may include the parabolic index with its weights in the measure. -/
structure TruncatedRows where
  X : P.X → Type*
  [measurable : ∀ i, MeasurableSpace (X i)]
  μ : ∀ i, Measure (X i)
  H : ∀ i, X i → Type*
  [normed : ∀ i x, NormedAddCommGroup (H i x)]
  [inner : ∀ i x, InnerProductSpace ℂ (H i x)]
  [complete : ∀ i x, CompleteSpace (H i x)]
  ι : ∀ i, X i → Type*
  basis : ∀ i x, HilbertBasis (ι i x) ℂ (H i x)
  kernel : V B.T.torus → ∀ i x, H i x →L[ℂ] H i x
  action : B.A.D.normOne → ∀ i x, H i x →L[ℂ] H i x

namespace TruncatedRows

open Langlands.TraceFormula.Truncation
attribute [local instance] measurable normed inner complete

variable {P} (A : P.TruncatedRows) {E W : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Group W] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ : W →* E ≃ₗᵢ[ℝ] E} {r R U N c C K : ℝ} {g : E → ℂ}
  {f : B.A.D.normOne} {u : (E → ℂ) → B.A.D.normOne}

/-- Trace norm of the truncated factor alone. -/
def mass (T : V B.T.torus) (i : P.X) (x : A.X i) : ℝ :=
  traceNormIn (A.basis i x) (A.kernel T i x)

/-- Integrand in the truncated polynomial. -/
def integrand (T : V B.T.torus) (a : B.A.D.normOne) (i : P.X) (x : A.X i) : ℂ :=
  operatorTrace ((A.kernel T i x).comp (A.action a i x))

private theorem trace_bound {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (S D : H →L[ℂ] H) (hs : IsTraceClass S) :
    0 ≤ traceNormIn b S ∧ ‖operatorTrace (S.comp D)‖ ≤ traceNormIn b S * ‖D‖ := by
  have h := (traceNormBounds.{_,_,_,_,0} H ι b S).1 hs
  have hn := (norm_nonneg _).trans (h.1.trans h.2.1)
  obtain ⟨ht, hl⟩ := h.2.2 H ι b (ContinuousLinearMap.id ℂ H) D
  have h' := (traceNormBounds.{_,_,0,0,0} H ι b _).1 ht
  refine ⟨hn, (h'.1.trans h'.2.1).trans (hl.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hn ContinuousLinearMap.norm_id_le)
    (norm_nonneg _)

/-- The transformed action has a scalar per output coordinate. A coordinate
which vanishes on both actions needs no spectral parameter. -/
def Diagonal (ρ : W →* E ≃ₗᵢ[ℝ] E) (r : ℝ) (f : B.A.D.normOne)
    (u : (E → ℂ) → B.A.D.normOne) (g : E → ℂ) (i : P.X) (x : A.X i) : Prop :=
  ∀ j, (∀ v, ⟪A.basis i x j, A.action (u g) i x v⟫_ℂ = 0) ∨
    ∃ y : HermitianStrip ρ r, P.radius i ≤ ‖Complex.imCLM.comp y.z‖ ∧
      ∀ v, ⟪A.basis i x j, A.action (u g) i x v⟫_ℂ =
        laplace g y.z * ⟪A.basis i x j, A.action f i x v⟫_ℂ

variable {A} {i : P.X} {x : A.X i}

theorem Diagonal.opNorm (h : A.Diagonal ρ r f u g i x) (hi : R ≤ P.radius i)
    (hU : 0 ≤ U) (hu : TailBound ρ r R g U) :
    ‖A.action (u g) i x‖ ≤ ‖A.action f i x‖ * U := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let b := A.basis i x
  have he : ‖b.repr (A.action (u g) i x v)‖ ≤ ‖b.repr ((U : ℂ) • A.action f i x v)‖ := by
    refine lp.norm_mono (by norm_num) fun j => ?_
    simp only [b, HilbertBasis.repr_apply_apply, inner_smul_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hU]
    rcases h j with h0 | ⟨y, hy, he⟩
    · rw [h0 v, norm_zero]
      positivity
    · rw [he v, norm_mul]
      exact mul_le_mul_of_nonneg_right (hu y (hi.trans hy)) (norm_nonneg _)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hU] at he
  refine he.trans ((mul_le_mul_of_nonneg_left ((A.action f i x).le_opNorm v) hU).trans_eq ?_)
  ring

theorem Diagonal.zero (h : A.Diagonal ρ r f u g i x) (hf : A.action f i x = 0) :
    A.action (u g) i x = 0 := by
  ext v
  apply (A.basis i x).repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  rcases h j with h0 | ⟨y, _, he⟩
  · simp [h0 v]
  · simp [he v, hf]

variable (A) (J : P.LabelPolynomials) (T : V B.T.torus)

/-- A trace-class estimate on the inverse Sobolev factor, uniform in
finite selections of labels. -/
structure MassBound (C : ℝ) : Prop where
  traceClass : ∀ i, ∀ᵐ x ∂A.μ i, IsTraceClass (A.kernel T i x)
  integrable : ∀ i, Integrable (A.mass T i) (A.μ i)
  total : ∀ s : Finset P.X, ∑ i ∈ s, ∫ x, A.mass T i x ∂A.μ i ≤ C

/-- Identification of a truncated polynomial value with the measured trace. -/
def Represents (a : B.A.D.normOne) (i : P.X) : Prop :=
  AEStronglyMeasurable (A.integrand T a i) (A.μ i) ∧
    J.value i a T = ∫ x, A.integrand T a i x ∂A.μ i

variable {A J T} {a : B.A.D.normOne}

theorem MassBound.row (h : A.MassBound T C) (he : A.Represents J T a i)
    (hd : ∀ᵐ x ∂A.μ i, ‖A.action a i x‖ ≤ K) :
    Integrable (A.integrand T a i) (A.μ i) ∧
      ‖J.value i a T‖ ≤ (∫ x, A.mass T i x ∂A.μ i) * K := by
  have hb : ∀ᵐ x ∂A.μ i, ‖A.integrand T a i x‖ ≤ A.mass T i x * K := by
    filter_upwards [h.traceClass i, hd] with x hs hx
    obtain ⟨hn, ht⟩ := trace_bound (A.basis i x) (A.kernel T i x) (A.action a i x) hs
    exact ht.trans (mul_le_mul_of_nonneg_left hx hn)
  have hi := (h.integrable i).mul_const K
  refine ⟨hi.mono' he.1 hb, ?_⟩
  rw [he.2, ← integral_mul_const]
  exact norm_integral_le_of_norm_le hi hb

theorem MassBound.sum (h : A.MassBound T C) (hK : 0 ≤ K) (s : Finset P.X)
    (he : ∀ i ∈ s, A.Represents J T a i)
    (hd : ∀ i ∈ s, ∀ᵐ x ∂A.μ i, ‖A.action a i x‖ ≤ K) :
    ∑ i ∈ s, ‖J.value i a T‖ ≤ C * K := by
  refine (Finset.sum_le_sum fun i hi => (h.row (he i hi) (hd i hi)).2).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.total s) hK

theorem inactive (he : ∀ T, B.T.chamber.Deep c T → A.Represents J T a i)
    (hz : ∀ᵐ x ∂A.μ i, A.action a i x = 0) : P.terms.J i a = 0 := by
  have hp : B.T.chamber.Continues B.T.degree 0 (J.value i a) := by
    refine ⟨J.polynomial i a, c, fun T ht => ?_⟩
    rw [(he T ht).2, Pi.zero_apply]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp only [integrand, hx, ContinuousLinearMap.comp_zero, operatorTrace_zero, Pi.zero_apply]
  have h0 : B.T.chamber.Continues B.T.degree 0 0 := ⟨Submodule.zero_mem _, c, fun _ _ => rfl⟩
  rw [← J.origin, hp.unique h0, Pi.zero_apply]

/-- A polynomial trace mass estimate and a uniform action bound for the
original test suffice. Only the support depth depends on the multiplier. -/
theorem envelope (A : P.TruncatedRows) (J : P.LabelPolynomials)
    (p : Seminorm ℝ (V B.T.torus)) (m : ℕ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hm : ∀ T, B.T.chamber.Deep c T → A.MassBound T ((1 + p T) ^ m * C))
    (ha : ∀ i, P.selectedLabel i → ∀ᵐ x ∂A.μ i, ‖A.action f i x‖ ≤ K)
    (hf : ∀ R : ℝ, ∃ s : Finset ℝ, ∀ i, P.selectedLabel i → P.radius i ≤ R →
      P.radius i ∉ s → ∀ᵐ x ∂A.μ i, A.action f i x = 0)
    (hd : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ i, P.selectedLabel i →
      ∀ᵐ x ∂A.μ i, A.Diagonal ρ r f u g i x)
    (he : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ T,
      B.T.chamber.Deep (c * (1 + N)) T → ∀ i, P.selectedLabel i → A.Represents J T (u g) i) :
    ∃ C', P.LabelEnvelope ρ u C' (1 + m) r := by
  refine J.envelope p m hc (mul_nonneg hC hK) one_pos hr ?_ ?_
  · intro R
    obtain ⟨s, hs⟩ := hf R
    refine ⟨s, fun N hN g hg i hi hR hne => ?_⟩
    by_contra hn
    apply hne
    refine inactive (fun T ht => he N hN g hg T ht i hi) ?_
    filter_upwards [hd N hN g hg i hi, hs i hi hR hn] with x hx hz
    exact hx.zero hz
  intro N hN g hg T ht R _ U hU hu s hs
  have hT := hm T (ht.mono (by nlinarith))
  refine (hT.sum (mul_nonneg hK hU.le) s (fun i hi => he N hN g hg T ht i (hs i hi).1)
    (fun i hi => ?_)).trans ?_
  · obtain ⟨hsel, hiR⟩ := hs i hi
    filter_upwards [hd N hN g hg i hsel, ha i hsel] with x hx hax
    exact (hx.opNorm hiR.le hU.le hu).trans (mul_le_mul_of_nonneg_right hax hU.le)
  · rw [one_mul, ← mul_assoc, mul_assoc _ C K]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp hN.le)) hU.le

end TruncatedRows
end Langlands.TraceFormula.Ordinary.GlobalInput.Spectrum
