import Langlands.TraceFormula.TwistedDiscrete.EllipticTest
import Langlands.TraceFormula.TwistedDiscrete.SpectralCounting

/-! # From elliptic spectral data to trace bounds for selected operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi InfiniteAdelicGroupPoints

universe u v w r

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
local notation "H" => AdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)
variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {J : Type w}

/-- Spectral data at a compact level. Each row is orthogonal to the fixed vectors,
or admits a scalar action with a frequency-independent lower bound. Only rows of
the second kind have to be counted. -/
structure EllipticRows (hs : SmoothOfRelativeDimension d G.X.hom) (B : Datum hG A)
    (ρ : Representation ℂ H E) (W : J → Submodule ℂ E) (K : Subgroup H) where
  n : ℕ
  X : Fin n → smoothModel F d
  Row : J → Type r
  basis : ∀ j, HilbertBasis (Row j) ℂ (W j)
  height : (Σ j, Row j) → ℝ
  mass : (Σ j, Row j) → ℝ
  constant : ℝ
  exponent : ℕ
  counting : SpectralCounting height mass constant exponent
  spectral : ∀ j i,
    (∀ v : E, (∀ k ∈ K, ρ k v = v) → inner ℂ (basis j i : E) v = 0) ∨
    (1 ≤ mass ⟨j, i⟩ ∧ ∀ p : A, ∃ s : ℂ, height ⟨j, i⟩ ≤ 4 * ‖s‖ ^ 2 ∧
      Eigenrow hs X ρ (heightTwist F G (B.frequency p).toLinearMap) (basis j i : E) s)

variable {hs : SmoothOfRelativeDimension d G.X.hom} {B : Datum hG A}
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  {W : J → Submodule ℂ E} [∀ j, CompleteSpace (W j)] (U : E ≃ₗᵢ[ℂ] E)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
  (f : CompactTest F G) (hf : ∀ k ∈ K, ∀ g, f.val (k * g) = f.val g)

include hK hf in
/-- The left level of the input test fixes the output even after normalization and
frequency shift. -/
theorem normalized_integral_fixed (p : A) (x : E) (k : H) (hk : k ∈ K) :
    ρ k (integratedOperator μ hρ hm (B.test f.val p) (B.integrable_test f.integrable p) x) =
      integratedOperator μ hρ hm (B.test f.val p) (B.integrable_test f.integrable p) x := by
  apply SelectedTrace.action_leftFixed ρ hρ μ hm _ (B.integrable_test f.integrable p) k _ x
  intro g
  simp only [Datum.test_apply, Datum.height, characterLog_mul,
    characterLog_eq_zero_on_compactSubgroup F G K hK hk, zero_add, hf k hk]

/-- The first vector in a compressed coefficient absorbs the orthogonal projection. -/
theorem inner_compressedTest (j : J) (p : A) (y x : W j) :
    inner ℂ y (Slice.compressedTest (B := B) f.integrable hρ hm W U j p x) =
      inner ℂ (y : E) (integratedOperator μ hρ hm (B.test f.val p)
        (B.integrable_test f.integrable p) (U (x : E))) := by
  simp [Slice.compressedTest, summandCompression]

variable (R : EllipticRows hs B ρ W K)

include hK hf in
/-- The same power of the same kernel operator works for all labels and frequencies. -/
theorem EllipticRows.comparison :
    (R.counting.rows (Nat.lt_succ_self R.exponent) R.basis).Comparison
      (Slice.compressedTest (B := B) f.integrable hρ hm W U)
      (Slice.compressedTest (B := B)
        ((ellipticTest hs R.X)^[2 * (R.exponent + 1)] f).integrable hρ hm W U) := by
  apply R.counting.rows_comparison_iterate (Nat.lt_succ_self R.exponent) R.basis
    (ellipticTest hs R.X) (fun g => Slice.compressedTest (B := B) g.integrable hρ hm W U) f
  intro j i p
  rcases R.spectral j i with ho | ⟨hmass, he⟩
  · left
    intro x
    rw [inner_compressedTest]
    exact ho _ (normalized_integral_fixed hρ hm hK f hf p (U (x : E)))
  obtain ⟨s, hge, hspectral⟩ := he p
  refine Or.inr ⟨hmass, s, hge, fun g x => ?_⟩
  rw [inner_compressedTest, inner_compressedTest]
  exact Eigenrow.inner_ellipticTest hs R.X hρ hm
    (CanonicalSelectedFourier.measurable_height B.frequency p)
    ((centralDeterminant B.θa : ℂ)⁻¹ * (Circle.exp (B.frequency p (characterLog F G B.a)) : ℂ))
    hspectral g (U (x : E))

variable [MeasurableSpace A] [BorelSpace A] (S : Slice B)

include S hK hf R in
/-- Uniform trace-class control with summable integrals over labels. -/
theorem EllipticRows.traceNormEstimate (hz : ∀ x y, ρ (B.lift x) y = y) :
    TraceNormEstimate (Slice.compressedTest (B := B) f.integrable hρ hm W U) := by
  let g := (ellipticTest hs R.X)^[2 * (R.exponent + 1)] f
  exact S.traceNormEstimate_of_rows f.integrable hρ hm hz W U
    (S.fourierRegular_of_adelicSmooth hs f.property.1 f.property.2.1)
    (R.counting.rows (Nat.lt_succ_self R.exponent) R.basis) g.integrable
    (S.fourierRegular_of_adelicSmooth hs g.property.1 g.property.2.1)
    (R.comparison hρ hm U hK f hf)

/-- The diagonal in the spectral basis gives absolute convergence of the traces
from the row bounds themselves. -/
theorem SpectralRows.absoluteTraces {Z : J → Type v} [∀ j, NormedAddCommGroup (Z j)]
    [∀ j, InnerProductSpace ℂ (Z j)] [∀ j, CompleteSpace (Z j)]
    (Q : SpectralRows Z) {T : ∀ j, A → Z j →L[ℂ] Z j} (ht : TraceNormEstimate T)
    {g : A → ℝ} (hg : Integrable g)
    (hd : ∀ j i p, ‖inner ℂ (Q.basis j i) (T j p (Q.basis j i))‖ ≤ Q.weight j i * g p) :
    AbsoluteTraces (fun j p => operatorTrace (T j p)) := by
  have hbound (j : J) (p : A) : ‖operatorTrace (T j p)‖ ≤ (∑' i, Q.weight j i) * g p := by
    have h := operatorTraceBasis (Z j) (T j p) _ (Q.basis j) (ht.2.1 j p)
    rw [h.2, traceIn, ← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm h.1).trans
      (h.1.tsum_le_tsum (fun i => hd j i p) ((Q.rows j).mul_right (g p)))
  have hi (j : J) : Integrable (fun p => operatorTrace (T j p)) :=
    (hg.const_mul _).mono' (ht.1 j) (Filter.Eventually.of_forall (hbound j))
  refine ⟨hi, (Q.labels.mul_right (∫ p, g p)).of_nonneg_of_le
    (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_⟩
  rw [← integral_const_mul]
  exact integral_mono (hi j).norm (hg.const_mul _) (hbound j)

include S hK hf R in
/-- The trace integrals are absolutely summable across labels. -/
theorem EllipticRows.absoluteTraces (hz : ∀ x y, ρ (B.lift x) y = y) :
    AbsoluteTraces (fun j p => operatorTrace
      (Slice.compressedTest (B := B) f.integrable hρ hm W U j p)) := by
  let g := (ellipticTest hs R.X)^[2 * (R.exponent + 1)] f
  let Q := R.counting.rows (Nat.lt_succ_self R.exponent) R.basis
  refine Q.absoluteTraces (R.traceNormEstimate hρ hm U hK f hf S hz)
    (S.integrable_frequencyMass (S.fourierRegular_of_adelicSmooth hs g.property.1 g.property.2.1)) ?_
  intro j i p
  have hn := (Q.basis j).orthonormal.norm_eq_one i
  refine (R.comparison hρ hm U hK f hf j i p (Q.basis j i)).trans
    (mul_le_mul_of_nonneg_left ?_ (Q.nonneg j i))
  refine (norm_inner_le_norm (Q.basis j i) _).trans ?_
  rw [hn, one_mul]
  simpa only [hn, mul_one] using
    S.compressedTest_le_frequencyMass g.integrable hρ hm hz W U j p (Q.basis j i)

open Langlands.Automorphic.GroupSchemeFunctions

variable (labels : Set (Label F G hs))
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))
  {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

include hK hf in
/-- The normalized discrete sum has the label bound when the main and inducing
representations have counted elliptic rows at the test level. -/
theorem labelTraceBound_of_ellipticRows
    (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (hz : ∀ l x y, P.ρP l (B.lift x) y = y)
    (R₀ : EllipticRows hs B B.action (fun j : labels => mainSpace j.val L V B) K)
    (R₁ : ∀ l, EllipticRows hs B (P.ρP l)
      (fun j : labels => selectedSpan ((selected j.val L V B P).selected l)) K) :
    LabelTraceBound labels L V B P f.integrable := by
  obtain ⟨S⟩ := nonempty_slice B
  apply labelTraceBound_of_components
  · exact R₀.absoluteTraces B.norm_action B.orbit B.U hK f hf S (B.action_lift hθ)
  · intro i
    exact (R₁ i.1).absoluteTraces (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
      (P.twistOp i) hK f hf S (hz i.1)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
