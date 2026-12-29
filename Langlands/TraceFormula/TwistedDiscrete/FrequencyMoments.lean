import Langlands.TraceFormula.TwistedDiscrete.BoundedTwistEstimate

/-! # Rapid decay and polynomial moments of partial Fourier mass -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open MeasureTheory CategoryTheory AlgebraicGeometry
open scoped ContDiff CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- A nonnegative measurable frequency majorant with pointwise decay at every
polynomial order. -/
structure RapidMajorant (g : A → ℝ) : Prop where
  measurable : AEStronglyMeasurable g volume
  nonneg : ∀ p, 0 ≤ g p
  decay : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, g p ≤ C * ((1 + ‖p‖) ^ n)⁻¹

variable {g : A → ℝ}

theorem RapidMajorant.mul_const (hg : RapidMajorant g) {c : ℝ} (hc : 0 ≤ c) :
    RapidMajorant (fun p => g p * c) := by
  refine ⟨hg.measurable.mul aestronglyMeasurable_const,
    fun p => mul_nonneg (hg.nonneg p) hc, fun n => ?_⟩
  obtain ⟨C, hC, h⟩ := hg.decay n
  refine ⟨C * c, mul_nonneg hC hc, fun p => ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (h p) hc

theorem RapidMajorant.moment (hg : RapidMajorant g) (k : ℕ) :
    Integrable (fun p => ‖p‖ ^ k * g p) := by
  let n := Module.finrank ℝ A + 1
  obtain ⟨C, hC, h⟩ := hg.decay (k + n)
  have htail : Integrable (fun p : A => ((1 + ‖p‖) ^ n)⁻¹) := by
    have hdim : (Module.finrank ℝ A : ℝ) < n := by exact_mod_cast Nat.lt_succ_self _
    refine (integrable_one_add_norm hdim).congr (ae_of_all _ fun p => ?_)
    simp only [Real.rpow_neg (show 0 ≤ 1 + ‖p‖ by positivity), Real.rpow_natCast]
  refine (htail.const_mul C).mono' ((continuous_norm.pow k).aestronglyMeasurable.mul hg.measurable)
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg p) k) (hg.nonneg p))]
  calc
    _ ≤ (1 + ‖p‖) ^ k * (C * ((1 + ‖p‖) ^ (k + n))⁻¹) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) (by linarith) _) (h p) (hg.nonneg p)
        (by positivity)
    _ = _ := by rw [pow_add]; field_simp

theorem RapidMajorant.integrable (hg : RapidMajorant g) : Integrable g := by
  simpa using hg.moment 0

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hG : IsConnectedReductive G} {B : Datum hG A} (S : Slice B)
  (hs : SmoothOfRelativeDimension d G.X.hom) (f : CompactTest F G)

local notation "H" => AdelicGroupPoints F G

include hs in
/-- Integrating over the zero fibre preserves rapid decay. Decay of order
`n` costs only the corresponding height derivatives of the original compact test. -/
theorem Slice.rapidMajorant_frequencyMass : RapidMajorant (S.frequencyMass f.val) := by
  have hr := S.fourierRegular_of_adelicSmooth hs f.property.1 f.property.2.1
  refine ⟨(S.integrable_frequencyMass hr).aestronglyMeasurable, S.frequencyMass_nonneg f.val,
    fun n => ?_⟩
  let φ := fun (y : H) (x : A) => B.splitTest f.val (y, x)
  have hd (i : ℕ) : Integrable (fun q : H × A => ‖iteratedFDeriv ℝ i (φ q.1) q.2‖)
      (S.measure.prod volume) := by
    have hi : Integrable (B.heightDerivative f.val i) Measure.haar :=
      (B.continuous_heightDerivative hs f.property.1 i).integrable_of_hasCompactSupport
        (B.heightDerivative_compact f.property.2.1 i)
    exact (S.product.integrable_comp_of_integrable hi).congr
      (ae_of_all _ fun q => B.heightDerivative_mul_lift f.val i q.1 q.2)
  have hB : Integrable (fun y => heightBound n (φ y)) S.measure :=
    ((S.integrable_splitTest f.integrable).norm.integral_prod_left.add
      ((integrable_finsetSum (Finset.range (n + 1)) (fun i _ => (hd i).integral_prod_left)).const_mul
        ((2 : ℝ) ^ n))).const_mul _
  have hrow : ∀ᵐ y ∂S.measure, ∀ i, Integrable (fun x => ‖iteratedFDeriv ℝ i (φ y) x‖) :=
    ae_all_iff.mpr fun i => (hd i).prod_right_ae
  refine ⟨∫ y, ‖heightBound n (φ y)‖ ∂S.measure, integral_nonneg fun _ => norm_nonneg _, fun p => ?_⟩
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hB.norm.mul_const _) ?_
  filter_upwards [hrow] with y hy
  have hφ : ContDiff ℝ ∞ (φ y) := contDiff_const.mul (B.smooth_mul_lift hs f.property.1 y)
  exact (fourier_le_heightBound n hφ hy p).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
