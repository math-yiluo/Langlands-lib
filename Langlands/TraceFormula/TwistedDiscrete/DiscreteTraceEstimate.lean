import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # A fixed-level elliptic bound for discrete trace norms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) Measure.haar)
  {D W : Submodule ℂ E} [CompleteSpace W] {K : Subgroup (AdelicGroupPoints F G)}
local notation "H" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)

/-- Compression of an ordinary compactly supported adelic test to a closed subspace. -/
def testCompression (W : Submodule ℂ E) [CompleteSpace W] (f : CompactTest F G) : W →L[ℂ] W :=
  W.orthogonalProjectionOnto ∘L integratedOperator dg hρ hm f.val f.integrable ∘L W.subtypeL

private theorem inner_testCompression (f : CompactTest F G) (y x : W) :
    ⟪y, testCompression hρ hm W f x⟫_ℂ =
      ⟪(y : E), integratedOperator dg hρ hm f.val f.integrable (x : E)⟫_ℂ := by
  simp [testCompression]

private theorem inner_testCompression_le (f : CompactTest F G) (y x : W) (hy : ‖y‖ = 1) :
    ‖⟪y, testCompression hρ hm W f x⟫_ℂ‖ ≤ (∫ g, ‖f.val g‖ ∂dg) * ‖x‖ := by
  rw [inner_testCompression]
  apply (norm_inner_le_norm _ _).trans
  rw [show ‖(y : E)‖ = 1 from hy, one_mul]
  exact integratedIsometricActionLinear_bound dg (boundedAction ρ hρ) (norm_boundedAction hρ)
    (aestronglyMeasurable_boundedAction dg hρ hm) _ f.integrable (x : E)

private theorem inner_testCompression_iterate (f : CompactTest F G) (y x : W) {s : ℂ}
    (hy : SmoothEigenrow hs X ρ (y : E) s) (m : ℕ) :
    ⟪y, testCompression hρ hm W ((ellipticTest hs X)^[m] f) x⟫_ℂ =
      s ^ m * ⟪y, testCompression hρ hm W f x⟫_ℂ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih,
      inner_testCompression, inner_testCompression]
    have hχ : AEStronglyMeasurable (fun g : H => ((1 : H →* Circle) g : ℂ)) dg :=
      aestronglyMeasurable_const
    simpa only [shiftedAction, SelectedFourier.shift_one] using
      Eigenrow.inner_ellipticTest hs X hρ hm hχ 1 hy.2 ((ellipticTest hs X)^[m] f) (x : E)

variable (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (hle : W ≤ D)

include hW hle in
/-- At fixed level one derivative order and constant work for all invariant closed
subspaces of `D`. The test only needs left invariance at this level. -/
theorem FixedSpectrum.traceEstimate (P : FixedSpectrum hs X ρ D K) (f : CompactTest F G)
    (hf : ∀ k ∈ K, ∀ g, f.val (k * g) = f.val g) :
    IsTraceClass (testCompression hρ hm W f) ∧ ∀ (S : Set W) (a : HilbertBasis S ℂ W),
      traceNormIn a (testCompression hρ hm W f) ≤
        (P.C * 2 ^ P.b * 2 ^ P.b * 2) *
          ∫ g, ‖((ellipticTest hs X)^[P.b + 1] f).val g‖ ∂dg := by
  classical
  obtain ⟨S, e, he⟩ := P.exists_basis hρ hW hle
  have hv (i : S) : ∃ c : ℂ,
      (c = 0 → ∀ v : E, (∀ k ∈ K, ρ k v = v) → ⟪(e i : E), v⟫_ℂ = 0) ∧
      (c ≠ 0 → (e i : E) ∈ P.block c) := by
    rcases he i with h | ⟨c, hn, hc⟩
    · exact ⟨0, fun _ => h, fun h0 => (h0 rfl).elim⟩
    exact ⟨c, fun h0 => (hn h0).elim, fun _ => hc⟩
  choose s hoff hon using hv
  let height (i : S) := if s i = 0 then (1 : ℝ) else ‖s i‖
  let mass (i : S) := if s i = 0 then (0 : ℝ) else 1
  have hrow (i : S) (hi : s i ≠ 0) : SmoothEigenrow hs X ρ (e i : E) (s i) :=
    ((P.mem _ _).mp (hon i hi)).2
  have hc : SpectralCounting height mass (P.C * 2 ^ P.b) P.b := by
    refine ⟨fun i => ?_, fun i => ?_, mul_nonneg P.counting.constant_nonneg (by positivity), ?_⟩
    · by_cases hi : s i = 0
      · simp [height, hi]
      rw [show height i = ‖s i‖ by simp [height, hi]]
      exact ((hrow i hi).one_le_re hs X hρ (e.orthonormal.norm_eq_one i)).trans (Complex.re_le_norm _)
    · unfold mass
      split <;> norm_num
    intro R hR t ht
    have ho : Orthonormal ℂ (fun i => (e i : E)) := e.orthonormal
    have h := P.count_orthonormal _ ho s R hR (t.filter (fun i => s i ≠ 0)) (fun i hi => by
      obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
      exact ⟨hon i hn, by simpa [height, hn] using ht i hi⟩)
    simpa only [mass, ← Finset.sum_boole, ne_eq, ite_not] using h
  let k := P.b + 1
  let B := ∫ g, ‖((ellipticTest hs X)^[k] f).val g‖ ∂dg
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  let c (i : S) := mass i / height i ^ k * B
  have hn (i : S) : 0 ≤ c i := mul_nonneg (div_nonneg (hc.nonneg i)
    (pow_nonneg (zero_le_one.trans (hc.one_le i)) _)) hB
  have hr (i : S) (x : W) : ‖⟪e i, testCompression hρ hm W f x⟫_ℂ‖ ≤ c i * ‖x‖ := by
    by_cases hi : s i = 0
    · rw [inner_testCompression, hoff i hi (integratedOperator dg hρ hm f.val f.integrable (x : E)) (fun u hu => SelectedTrace.action_leftFixed
        ρ hρ dg hm f.val f.integrable u (hf u hu) (x : E)), norm_zero]
      exact mul_nonneg (hn i) (norm_nonneg _)
    have h := inner_testCompression_le hρ hm ((ellipticTest hs X)^[k] f) (e i) x
      (e.orthonormal.norm_eq_one i)
    rw [inner_testCompression_iterate hρ hm f _ _ (hrow i hi) k, norm_mul, norm_pow] at h
    simp only [c, height, mass, ite_eq_right hi, one_div, mul_assoc]
    exact (le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr hi) k)).mpr h
  obtain ⟨ht, ha⟩ := traceNorm_le_of_rows e _ hn ((hc.summable (Nat.lt_succ_self _)).mul_right B) hr
  refine ⟨ht, fun T a => (ha T a).trans ?_⟩
  unfold c
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (hc.tsum_le (Nat.lt_succ_self _)) hB

/-- The count at each compact open finite level implies trace class on every
closed invariant subspace of the discrete part. -/
theorem CountedDiscreteSpectrum.isTraceClass (R : CountedDiscreteSpectrum hs ρ)
    (hinv : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (hsub : W ≤ discretePart ρ) (f : CompactTest F G) :
    IsTraceClass (testCompression hρ hm W f) := by
  obtain ⟨U, hU, hf⟩ := f.exists_level
  exact ((R.level U hU).traceEstimate hρ hm hinv hsub f hf).1

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
