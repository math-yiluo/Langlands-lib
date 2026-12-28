import Langlands.TraceFormula.Ordinary.OutsideEstimate
import Langlands.TraceFormula.Ordinary.Normalized
import Langlands.TraceFormula.TwistedDiscrete.SmoothHeightLift

/-! # Pairing outside estimates with height twists of adelic tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  (e : RealCharacterDual F G ≃L[ℝ] A)

local notation "H" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)

/-- Pair an adelic test with a scalar coefficient twisted at the height frequency `p`. -/
def heightPairing (f m : H → ℂ) (p : A) : ℂ :=
  ∫ g, (𝐞 (-⟪e (characterLog F G g), p⟫) : ℂ) * f g * m g ∂dg

/-- A continuous bounded coefficient trivial along the positive split centre. -/
def BoundedCoefficient (m : H → ℂ) : Prop :=
  Continuous m ∧ (∀ g, ‖m g‖ ≤ 1) ∧ ∀ g z, z ∈ canonicalSubgroup F G → m (g * z) = m g

variable {f m : AdelicGroupPoints F G → ℂ}

omit [FiniteDimensional ℝ A] in
theorem measurable_heightPairing (hf : Continuous f) (hm : Continuous m) :
    Measurable (heightPairing e f m) := by
  have h : Continuous (fun q : A × H =>
      (𝐞 (-⟪e (characterLog F G q.2), q.1⟫) : ℂ) * f q.2 * m q.2) := by
    have hc := continuous_characterLog F G
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

variable (hG : IsConnectedReductive G)
local notation "D" => ordinaryDatum hG e

/-- Disintegrate over the zero fibre before estimating the oscillatory integral. -/
theorem heightPairing_eq (S : Slice D) (hf : Integrable f dg) (hm : BoundedCoefficient m) (p : A) :
    heightPairing e f m p = ∫ g, heightFourier ((D).splitTest f) p g * m g ∂S.measure := by
  have hi : Integrable (fun g => (D).test f p g * m g) dg := by
    have h := (D).integrable_test hf p
    refine h.norm.mono' (h.aestronglyMeasurable.mul hm.1.aestronglyMeasurable) ?_
    filter_upwards with g
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hm.2.1 g)
  have hprod := S.product.integrable_comp_of_integrable hi
  have hmap := hi.aestronglyMeasurable
  rw [← S.product.map_eq] at hmap
  have he : heightPairing e f m p = ∫ g, (D).test f p g * m g ∂dg := by
    simp only [heightPairing, ordinaryDatum.test_apply]
  rw [he, ← S.product.map_eq, integral_map S.product.measurable.aemeasurable hmap]
  change (∫ q, ((fun g => (D).test f p g * m g) ∘ (fun q : H × A => q.1 * (D).lift q.2)) q
    ∂S.measure.prod volume) = _
  rw [integral_prod _ hprod]
  apply integral_congr_ae
  filter_upwards [S.zero] with g hg
  rw [heightFourier_apply, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [hm.2.2 g _ ((D).lift_mem x), Datum.test_apply, Datum.height_mul_lift, hg, zero_add,
    Datum.splitTest, mul_comm (centralDeterminant (D).θa : ℂ)⁻¹]
  simp only [mul_assoc]

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

include hG hsmooth in
/-- All normalized bounded coefficients have a common rapid decay bound for this test. -/
theorem heightPairing_decay (hf : IsAdelicSmoothFunction F G f) (hk : HasCompactSupport f)
    (n : ℕ) : ∃ C : ℝ, ∀ m : H → ℂ, BoundedCoefficient m → ∀ p,
      ‖heightPairing e f m p‖ * (1 + ‖p‖) ^ n ≤ C := by
  obtain ⟨S⟩ := nonempty_slice D
  have hi : Integrable f dg := hf.1.integrable_of_hasCompactSupport hk
  have hd : ∀ j, Integrable (fun q : H × A =>
      ‖iteratedFDeriv ℝ j (fun x => (D).splitTest f (q.1, x)) q.2‖) (S.measure.prod volume) := by
    intro j
    have h : Integrable ((D).heightDerivative f j) dg :=
      ((D).continuous_heightDerivative hsmooth hf j).integrable_of_hasCompactSupport
        ((D).heightDerivative_compact hk j)
    exact (S.product.integrable_comp_of_integrable h).congr
      (ae_of_all _ fun q => (D).heightDerivative_mul_lift f j q.1 q.2)
  let B := fun g => heightBound n (fun x => (D).splitTest f (g, x))
  have hB : Integrable B S.measure :=
    ((S.integrable_splitTest hi).norm.integral_prod_left.add ((integrable_finsetSum
      (Finset.range (n + 1)) (fun j _ => (hd j).integral_prod_left)).const_mul
      ((2 : ℝ) ^ n))).const_mul _
  have hrow : ∀ᵐ g ∂S.measure, ∀ j, Integrable (fun x => ‖iteratedFDeriv ℝ j
      (fun z => (D).splitTest f (g, z)) x‖) := ae_all_iff.mpr fun j => (hd j).prod_right_ae
  refine ⟨∫ g, B g ∂S.measure, fun m hm p => ?_⟩
  rw [heightPairing_eq e hG S hi hm, ← le_div_iff₀ (by positivity), div_eq_mul_inv,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hB.mul_const _)
  filter_upwards [hrow] with g hg
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hm.2.1 g)).trans ?_
  exact fourier_le_heightBound n (contDiff_const.mul ((D).smooth_mul_lift hsmooth hf g)) hg p

include hG hsmooth in
theorem integrable_heightPairing {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {r : X → ℂ}
    (hr : AnalyticEstimate r) (ν : Measure X) [ν.IsAddHaarMeasure]
    (hf : IsAdelicSmoothFunction F G f) (hk : HasCompactSupport f) (hm : BoundedCoefficient m)
    (j : X → A) (hj : Measurable j) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x, 1 + ‖x‖ ≤ c * (1 + ‖j x‖)) :
    Integrable (fun x => r x * heightPairing e f m (j x)) ν := by
  refine hr.integrable_mul ν ((measurable_heightPairing e hf.1 hm.1).comp hj).aestronglyMeasurable
    (fun n => ?_)
  obtain ⟨C, hC⟩ := heightPairing_decay e hG hsmooth hf hk n
  refine ⟨C * c ^ n, fun x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb x) n) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_comm (c ^ n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC m hm (j x)) (pow_nonneg hc _)

end Langlands.TraceFormula.Ordinary.OutsideRatios
