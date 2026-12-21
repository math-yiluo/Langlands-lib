import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice
import Langlands.TraceFormula.TwistedDiscrete.LabelTraceBound
import Langlands.Analysis.HilbertSchmidtIntegralKernel

/-! # Normalized discrete trace on the zero-height coset -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w

section Estimates

variable {X : Type*} [MeasureSpace X]

/-- Pointwise trace class with a common integrable majorant of the absolute
trace diagonal in one countable basis of the selected space. -/
def FrequencyEstimate {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : X → E →L[ℂ] E) : Prop :=
  (∀ p, IsTraceClass (T p)) ∧ ∃ (s : Set E) (_ : Countable s) (b : HilbertBasis s ℂ E)
    (g : X → ℝ), Integrable g ∧ ∀ᵐ p, (∑' j, ‖inner ℂ (b j) (T p (b j))‖) ≤ g p

/-- Specialize the joint estimate to one separable block. -/
theorem TraceNormEstimate.frequency [Zero X] {J : Type*} {E : J → Type v}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, CompleteSpace (E j)] {T : ∀ j, X → E j →L[ℂ] E j}
    (hT : TraceNormEstimate T) (hn : TraceNormBoundsStatement.{v,v,0,0,0})
    (j : J) [TopologicalSpace.SeparableSpace (E j)] : FrequencyEstimate (T j) := by
  obtain ⟨_, ht, g, hg, _, hle⟩ := hT
  obtain ⟨s, b, _⟩ := ht j 0
  refine ⟨ht j, s, countable_of_hilbertBasis b, b, g j, hg j, ?_⟩
  filter_upwards [hle j] with p hp
  exact ((hn (E j) s b (T j p)).1 (ht j p)).2.1.trans (hp s b)

/-- Integrated diagonal domination follows by bounding every finite subsum
before passing to the unordered series. -/
theorem FrequencyEstimate.diagonal {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : X → E →L[ℂ] E} (hT : FrequencyEstimate T)
    (hi : ∀ y : E, Integrable (fun p => inner ℂ y (T p y))) :
    ∃ (s : Set E) (_ : Countable s) (b : HilbertBasis s ℂ E),
      Summable (fun j => ∫ p, ‖inner ℂ (b j) (T p (b j))‖) := by
  obtain ⟨ht, s, hs, b, g, hg, hle⟩ := hT
  refine ⟨s, hs, b, summable_of_sum_le (c := ∫ p, g p)
    (fun j => integral_nonneg fun p => norm_nonneg _) fun u => ?_⟩
  rw [← integral_finsetSum u (fun j _ => (hi (b j)).norm)]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => (hi (b j)).norm)) hg ?_
  filter_upwards [hle] with p hp
  exact ((operatorTraceBasis E (T p) s b (ht p)).1.sum_le_tsum u
    (fun _ _ => norm_nonneg _)).trans hp

end Estimates

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}

local notation "H" => AdelicGroupPoints F G
local notation "D" => RealCharacterDual F G
local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "μ" => (Measure.haar : Measure H)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

namespace Slice

variable {B : Datum hG A} (S : Slice B) {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))

/-- Fourier integrability and continuity at zero in the height coordinate. -/
def FourierRegular (f : H → ℂ) : Prop :=
  Integrable (fun q : H × A => heightFourier (B.splitTest f) q.2 q.1) (S.measure.prod volume) ∧
  ∀ᵐ g ∂S.measure, ContinuousAt (fun x => B.splitTest f (g, x)) 0

variable (hr : S.FourierRegular f)
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  (hz : ∀ x y, ρ (B.lift x) y = y)

/-- The operator of the normalized test on the zero fibre, before twisting. -/
def operator : E →L[ℂ] E :=
  integratedOperator S.measure hρ (S.orbit hm hz) (fun g => B.splitTest f (g, 0))
    (integrable_slice S.measure (S.integrable_splitTest hf) hr.1 hr.2)

/-- Fourier inversion for one twisted compression in the adelic coordinates. -/
theorem integral_compression (W : Submodule ℂ E) [CompleteSpace W] (U : E →L[ℂ] E)
    (hT : FrequencyEstimate (fun p => summandCompression W
      (integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) ∘L U)))
    (h0 : IsTraceClass (summandCompression W (S.operator hf hr hρ hm hz ∘L U))) :
    Integrable (fun p => operatorTrace (summandCompression W
      (integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) ∘L U))) ∧
    (∫ p, operatorTrace (summandCompression W
      (integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) ∘L U))) =
      operatorTrace (summandCompression W (S.operator hf hr hρ hm hz ∘L U)) := by
  simp_rw [S.integrated_eq hm hz hρ hf] at hT ⊢
  obtain ⟨s, hs, b, hsum⟩ := hT.diagonal (fun y => by
    have hw := integrable_weight_smul_heightTwistedOperator S.measure hρ (S.orbit hm hz)
      (S.integrable_splitTest hf) hr.1 (fun _ => (1 : ℂ)) continuous_const
      (fun _ => norm_one) (U y)
    simp only [one_smul] at hw
    simp only [inner_summandCompression, ContinuousLinearMap.comp_apply]
    exact hw.const_inner (y : E))
  have hi : FourierInput S.measure hρ (S.orbit hm hz) (S.integrable_splitTest hf)
      hr.1 hr.2 W U b := by
    refine ⟨hT.1, h0, ?_⟩
    simpa only [inner_summandCompression, ContinuousLinearMap.comp_apply] using hsum
  exact hi.integral_trace

end Slice

variable (s : Label F G hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))
variable (B : Datum hG A)
variable {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
variable {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
  (S : Slice B) (hr : S.FourierRegular f)
  (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
  (hz : ∀ l x y, P.ρP l (B.lift x) y = y)

/-- The selected discrete operators of the test on the coset of height zero.
The twists and the selections agree with `piDisc`. -/
def sliceDisc : Operators s L V B P where
  main := summandCompression (mainSpace s L V B)
    (S.operator hf hr B.norm_action B.orbit (B.action_lift hθ) ∘L
      B.U.toContinuousLinearEquiv.toContinuousLinearMap)
  proper i := summandCompression (selectedSpan ((selected s L V B P).selected i.1))
    (S.operator hf hr (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hz i.1) ∘L
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- The coefficient at height zero equals the weighted trace of the selected
operators on the zero fibre, provided the test and trace bounds hold. -/
theorem coefficient_zero_eq_slice
    (hm : FrequencyEstimate (fun p => mainOp s L V B hf p))
    (hp : ∀ i, FrequencyEstimate (fun p => (piDisc s L V B P hf p).proper i))
    (h0 : Operators.Traceable s L V B P (sliceDisc s L V B P hf S hr hθ hz)) :
    IntegrableTraces s L V B P hf ∧
    coefficient s L V B P hf 0 = Operators.trace s L V B P (sliceDisc s L V B P hf S hr hθ hz) := by
  have hmain : Integrable (fun p => operatorTrace (mainOp s L V B hf p)) ∧
      (∫ p, operatorTrace (mainOp s L V B hf p)) =
        operatorTrace (sliceDisc s L V B P hf S hr hθ hz).main :=
    S.integral_compression hf hr B.norm_action B.orbit (B.action_lift hθ)
      (mainSpace s L V B) B.U.toContinuousLinearEquiv.toContinuousLinearMap hm h0.1
  have hproper (i : Σ l, RegularClass (levi l)) :
      Integrable (fun p => operatorTrace ((piDisc s L V B P hf p).proper i)) ∧
      (∫ p, operatorTrace ((piDisc s L V B P hf p).proper i)) =
        operatorTrace ((sliceDisc s L V B P hf S hr hθ hz).proper i) :=
    S.integral_compression hf hr (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hz i.1)
      (selectedSpan ((selected s L V B P).selected i.1))
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap (hp i) (h0.2 i)
  have hi : IntegrableTraces s L V B P hf := ⟨hmain.1, fun i => (hproper i).1⟩
  refine ⟨hi, ?_⟩
  rw [(coefficient_zero_split s L V B P hf hi).2, hmain.2, Operators.trace]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hproper i).2)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
