import Langlands.TraceFormula.Ordinary.ProperAbsolute
import Langlands.TraceFormula.Ordinary.SliceMajorant

/-! # Joint integration of the normalized GL₂ exchange -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CompactlySupported
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.MeasuredGLTwo

private theorem sum_product {I Q P : Type*} [MeasurableSpace Q] [MeasurableSpace P]
    {dq : Measure Q} [IsProbabilityMeasure dq] {dp : Measure P} [SFinite dp]
    (u : I → Q × P → ℂ) (r : I → Q → ℂ) (φ : P → ℂ)
    (hr : ∀ i, Integrable (r i) dq) (hφ : Integrable φ dp)
    (hM : ∃ M : I → ℝ, Summable M ∧ ∀ i q, ‖r i q‖ ≤ M i)
    (he : ∀ i x, u i x = r i x.1 * φ x.2) :
    (∀ i, Integrable (u i) (dq.prod dp)) ∧
    Summable (fun i => ∫ x, ‖u i x‖ ∂dq.prod dp) ∧
    Integrable (fun x => ∑' i, u i x) (dq.prod dp) ∧
    HasSum (fun i => ∫ x, u i x ∂dq.prod dp) (∫ x, ∑' i, u i x ∂dq.prod dp) := by
  obtain ⟨M, hM, hb⟩ := hM
  have hi (i : I) : Integrable (u i) (dq.prod dp) := by
    rw [show u i = _ from funext (he i)]
    exact (hr i).mul_prod hφ
  have hs : Summable (fun i => ∫ q, ‖r i q‖ ∂dq) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) ?_ hM
    intro i
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hr i).norm (integrable_const (M i)) (hb i)
  have ht : Summable (fun i => ∫ x, ‖u i x‖ ∂dq.prod dp) := by
    simp_rw [he, norm_mul]
    exact (hs.mul_right (∫ p, ‖φ p‖ ∂dp)).congr fun i =>
      (integral_prod_mul (μ := dq) (ν := dp) (fun q => ‖r i q‖) (fun p => ‖φ p‖)).symm
  let s := Function.support M
  have : Countable s := hM.countable_support.to_subtype
  have hz (i : I) (h : M i = 0) (x : Q × P) : u i x = 0 := by
    have h0 := norm_le_zero_iff.mp ((hb i x.1).trans_eq h)
    rw [he, h0, zero_mul]
  have eq : (fun x => ∑' i : s, u i x) = (fun x => ∑' i, u i x) := by
    funext x
    exact tsum_subtype_eq_of_support_subset (f := fun i => u i x) (s := s)
      (fun i h hi => h (hz i hi x))
  refine ⟨hi, ht, ?_, ?_⟩
  · rw [← eq]
    exact KernelDiagonal.integrable_tsum_of_summable_integral_norm (fun i : s => hi i)
      (ht.subtype s)
  · have hsub : Function.support (fun i => ∫ x, u i x ∂dq.prod dp) ⊆ s := by
      intro i h hi
      exact h (by simp only [hz i hi, integral_zero])
    rw [← eq]
    exact (hasSum_subtype_iff_of_support_subset hsub).mp
      (hasSum_integral_of_summable_integral_norm (fun i : s => hi i) (ht.subtype s))

open scoped CategoryTheory.MonObj
open CentralFibre TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete
open scoped FourierTransform SchwartzMap

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (L : AdelicLevels ℚ GLTwo.G) (V : Finset (Langlands.Global.FinitePlace ℚ))
    (b : HeightProfile (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (A : CentralDatum ℚ GLTwo.G) (ha : ∀ z : A.principal, A.onKernel z.val = 1)
    [MeasurableSpace (LeftQuotient A.principal)] [BorelSpace (LeftQuotient A.principal)]
    (dq : Measure (LeftQuotient A.principal)) [IsProbabilityMeasure dq]
    (hr : ∀ z, MeasurePreserving (rightTranslate A.principal z) dq dq)
    [MeasurableSpace (LeftQuotient (kernel A.Z))] (dbar : Measure (LeftQuotient (kernel A.Z)))
    (hbar : IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar (borels hF).D.hG e) A.dz dbar)
    (hK : standardCompacts.K = A.D.K) (g : A.D.normOne)

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "C₀" => component hF e hA hC frame A ha dq hr dbar hbar
local notation "dn" => ordinaryDatum.fibreHaar (InductionData.hG (GLTwoBorels.D (borels hF))) e
local notation "T" => AtZero.properTerm (DiscreteData.terms D₀) j₀
local notation "hp" => proper_finiteProfiles hF e hA hC frame A.D hK (DiscreteData.atRadius D₀ t) j₀
local notation "Q" => LeftQuotient A.principal
local notation "P" => EuclideanSpace ℝ (Fin n)

/-- The proper frequency trace of a single label, multiplied by the central
character on the chosen representative of the quotient variable. -/
def exchangeIntegrand (a : (D₀).LabelFibre L V t) (x : Q × P) : ℂ :=
  (D₀).terms.properFrequency L.L V a.val e b (CentralLift.translate x.1.out g.val) x.2 *
    (A.onKernel x.1.out : ℂ)

local notation "U" => exchangeIntegrand hF e hA hC frame L V b t A g

include ha hr hbar hK

/-- Absolute convergence on the product of the central quotient and frequency
space. The label type need not be countable. -/
theorem exchangeIntegrand_absolute :
    (∀ a, Integrable (U a) (dq.prod volume)) ∧
    Summable (fun a => ∫ x, ‖U a x‖ ∂dq.prod volume) ∧
    Integrable (fun x => ∑' a, U a x) (dq.prod volume) ∧
    HasSum (fun a => ∫ x, U a x ∂dq.prod volume)
      (∫ x, ∑' a, U a x ∂dq.prod volume) := by
  let r (a : (D₀).LabelFibre L V t) (q : Q) :=
    (T).trace (((D₀).slices L V t).classes a) dn (CentralLift.translate q.out g.val) *
      (A.onKernel q.out : ℂ)
  obtain ⟨hi, M, hm, hb⟩ := (C₀).term_slice_majorant L V t (some j₀) hp g
  refine sum_product U r (fun p => (1 / 4 : ℂ) * 𝓕 b.val p) hi
    ((𝓕 b.val).integrable.const_mul _) ⟨M, hm, ?_⟩ ?_
  · intro a q
    unfold r
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact hb a q.out
  · intro a x
    have he := ((D₀).properBlockTrace_spec L V e b t j₀ A.D hp g A.central_kernel x.1.out).2 a x.2
    unfold exchangeIntegrand AtZero.properFrequency
    rw [proper_sum hF e hA hC frame]
    change 1 / 4 * (D₀).properBlockTrace L V e b t j₀
      (CentralLift.translate x.1.out g.val) a x.2 * _ = _
    rw [he]
    unfold r
    ac_rfl

/-- Integrate each label on the product before summing. The result is the
weighted exchange on the original test at the given level. -/
theorem exchangeIntegrand_hasSum (B : A.Level) (h : B.MatchesOutside L V)
    (hc : OutsideAlgebra.SphericalOff L V) (f : B.space)
    (hl : A.project g = extend B.V A.Z B.K A.ζ f.val) :
    HasSum (fun a => ∫ x, U a x ∂dq.prod volume)
      (exchangeAt hF e hA hC frame A ha dq hr dbar hbar hK t B f) := by
  obtain ⟨_, _, hi, hs⟩ :=
    exchangeIntegrand_absolute hF e hA hC frame L V b t A ha dq hr dbar hbar hK g
  rw [← (normalizedExchangeRadius_average hF e hA hC frame L V b t A ha dq hr dbar hbar hK g
    B h hc f hl).2]
  suffices he : (∫ x, ∑' a, U a x ∂dq.prod volume) =
      CentralProjection.average A.principal dq A.onKernel
        (fun z => normalizedExchangeRadius hF e hA hC frame L V b t
          (CentralLift.translate z g.val)) by
    rw [← he]
    exact hs
  rw [integral_prod _ hi]
  unfold CentralProjection.average
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [exchangeIntegrand, tsum_mul_right, integral_mul_const]
  exact congrArg (· * (A.onKernel q.out : ℂ))
    (integral_tsum_properFrequency hF e hA hC frame L V b t A.D hK g A.central_kernel q.out).2

end Langlands.TraceFormula.Ordinary.MeasuredGLTwo
