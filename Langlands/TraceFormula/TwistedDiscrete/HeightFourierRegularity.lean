import Langlands.TraceFormula.TwistedDiscrete.NormalizedSliceTrace
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # A height derivative criterion for Fourier regularity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

/-- Integrals of the norms of derivatives through order `d`, with the constants
in the Fourier decay estimate. -/
def heightBound (d : ℕ) (φ : A → ℂ) : ℝ :=
  2 ^ d * ((∫ x, ‖φ x‖) + 2 ^ d *
    ∑ n ∈ Finset.range (d + 1), ∫ x, ‖iteratedFDeriv ℝ n φ x‖)

theorem fourier_le_heightBound (d : ℕ) {φ : A → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hi : ∀ n, Integrable (fun x => ‖iteratedFDeriv ℝ n φ x‖)) (p : A) :
    ‖𝓕 φ p‖ ≤ heightBound d φ * ((1 + ‖p‖) ^ d)⁻¹ := by
  have hder : ∀ (k n : ℕ), (k : ℕ∞) ≤ 0 → (n : ℕ∞) ≤ ⊤ →
      Integrable (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n φ x‖) := by
    intro k n hk _
    have hk' : k = 0 := by simpa using hk
    simpa only [hk', pow_zero, one_mul] using hi n
  have hhigh := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) hφ hder
    (k := 0) (n := d) (by simp) le_top p
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add,
    Finset.range_one, Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply]
    at hhigh
  have hp : (1 + ‖p‖) ^ d ≤ (2 : ℝ) ^ d * (1 + ‖p‖ ^ d) := by
    by_cases h : ‖p‖ ≤ 1
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2) d).trans
        (le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg (norm_nonneg p) d]))
    · calc
        _ ≤ (2 * ‖p‖) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.norm_fourier_le_integral_norm φ p) hhigh)
    (by positivity)

/-- Partial Fourier integrability on an arbitrary base from integrable derivatives
along the Euclidean factor. -/
theorem integrable_partial_of_derivatives {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (ν : Measure Y) [SFinite ν] {F : Y × A → ℂ} (hc : Continuous F)
    (hs : ∀ y, ContDiff ℝ ∞ (fun x => F (y, x)))
    (hd : ∀ n, Integrable (fun q : Y × A =>
      ‖iteratedFDeriv ℝ n (fun x => F (q.1, x)) q.2‖) (ν.prod volume)) :
    Integrable (fun q : Y × A => heightFourier F q.2 q.1) (ν.prod volume) := by
  let d := Module.finrank ℝ A + 1
  have hF : Integrable (fun q => ‖F q‖) (ν.prod volume) := by
    simpa only [norm_iteratedFDeriv_zero, Prod.mk.eta] using hd 0
  have hB : Integrable (fun y => heightBound d (fun x => F (y, x))) ν :=
    (hF.integral_prod_left.add ((integrable_finsetSum (Finset.range (d + 1))
      (fun n _ => (hd n).integral_prod_left)).const_mul ((2 : ℝ) ^ d))).const_mul _
  have htail : Integrable (fun p : A => ((1 + ‖p‖) ^ d)⁻¹) := by
    have hdim : (Module.finrank ℝ A : ℝ) < d := by exact_mod_cast Nat.lt_succ_self _
    refine (integrable_one_add_norm hdim).congr (ae_of_all _ fun p => ?_)
    simp only [Real.rpow_neg (show 0 ≤ 1 + ‖p‖ by positivity), Real.rpow_natCast]
  refine (hB.mul_prod htail).mono' ?_ ?_
  · have h : Continuous (fun q : (Y × A) × A =>
        (𝐞 (-⟪q.2, q.1.2⟫) : ℂ) * F (q.1.1, q.2)) := by fun_prop
    simp_rw [heightFourier_apply]
    exact h.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · have hrow : ∀ᵐ y ∂ν, ∀ n, Integrable (fun x => ‖iteratedFDeriv ℝ n
        (fun z => F (y, z)) x‖) := ae_all_iff.mpr fun n => (hd n).prod_right_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrow] with q hq
    exact fourier_le_heightBound d (hs q.1) hq q.2


variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  (B : Datum hG A)

local notation "H" => AdelicGroupPoints F G

/-- Norm of the order `n` height derivative of the normalized test, evaluated
at height increment zero at each adelic point. -/
def Datum.heightDerivative (f : H → ℂ) (n : ℕ) (g : H) : ℝ :=
  ‖iteratedFDeriv ℝ n (fun x => B.splitTest f (g, x)) 0‖

omit [MeasurableSpace A] [BorelSpace A] in
theorem Datum.heightDerivative_mul_lift (f : H → ℂ) (n : ℕ) (g : H) (x : A) :
    B.heightDerivative f n (g * B.lift x) =
      ‖iteratedFDeriv ℝ n (fun y => B.splitTest f (g, y)) x‖ := by
  have hshift : (fun y => B.splitTest f (g * B.lift x, y)) =
      fun y => B.splitTest f (g, x + y) := by
    funext y
    have hmul : B.lift (x + y) = B.lift x * B.lift y :=
      map_mul B.split.z (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    simp only [splitTest, hmul, mul_assoc]
  rw [heightDerivative, hshift, iteratedFDeriv_comp_add_left (f := fun y => B.splitTest f (g, y)),
    add_zero]

omit [MeasurableSpace A] [BorelSpace A] in
theorem Datum.heightDerivative_compact {f : H → ℂ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (B.heightDerivative f n) := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  intro g hg
  have hn : (0 : A) ∈ Function.support (iteratedFDeriv ℝ n (fun x => B.splitTest f (g, x))) := by
    exact norm_ne_zero_iff.mp hg
  have hmem := support_iteratedFDeriv_subset n hn
  have hsub : tsupport (fun x => B.splitTest f (g, x)) ⊆
      (fun x => g * B.lift x) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage (continuous_const.mul B.continuous_lift))
    intro x hx
    apply subset_closure
    intro he
    change f (g * B.lift x) = 0 at he
    exact hx (by simp [splitTest, he])
  simpa only [Set.mem_preimage, B.lift_zero, mul_one] using hsub hmem

variable {B} {f : AdelicGroupPoints F G → ℂ} (S : Slice B)

/-- A criterion on the full adelic test for the Fourier regularity input. -/
theorem Slice.fourierRegular_of_derivatives (hc : Continuous f)
    (hs : ∀ g, ContDiff ℝ ∞ (fun x => f (g * B.lift x)))
    (hd : ∀ n, Integrable (B.heightDerivative f n) Measure.haar) : S.FourierRegular f := by
  refine ⟨integrable_partial_of_derivatives S.measure (B.continuous_splitTest hc)
    (fun g => contDiff_const.mul (hs g)) (fun n => ?_), ?_⟩
  · exact (S.product.integrable_comp_of_integrable (hd n)).congr
      (ae_of_all _ fun q => B.heightDerivative_mul_lift f n q.1 q.2)
  · exact ae_of_all _ fun g => ((B.continuous_splitTest hc).comp
      (continuous_const.prodMk continuous_id)).continuousAt

/-- For compact support, continuity of the height derivatives suffices. -/
theorem Slice.fourierRegular_of_compact (hc : Continuous f) (hk : HasCompactSupport f)
    (hs : ∀ g, ContDiff ℝ ∞ (fun x => f (g * B.lift x)))
    (hd : ∀ n, Continuous (B.heightDerivative f n)) : S.FourierRegular f :=
  S.fourierRegular_of_derivatives hc hs fun n =>
    (hd n).integrable_of_hasCompactSupport (B.heightDerivative_compact hk n)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
