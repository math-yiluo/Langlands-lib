import Langlands.TraceFormula.TwistedDiscrete.NormalizedSliceTrace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Normalized height profiles and separated tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj FourierTransform SchwartzMap
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

universe u v w

/-- A Schwartz function of the real height with prescribed value at zero. -/
structure HeightProfile (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] where
  val : 𝓢(A, ℂ)
  zero : val 0 = 1

namespace HeightProfile

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- A compactly supported choice, equal to one on the unit ball. -/
def bump (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] :
    HeightProfile A := by
  let b : ContDiffBump (0 : A) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_⟩
  change (b 0 : ℂ) = 1
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]

theorem compact_bump : HasCompactSupport (bump A).val := by
  let b : ContDiffBump (0 : A) := ⟨1, 2, one_pos, one_lt_two⟩
  exact b.hasCompactSupport.comp_left (show Complex.ofRealCLM 0 = 0 from rfl)

variable [MeasurableSpace A] [BorelSpace A] (b : HeightProfile A)

theorem integral_fourier : (∫ p, 𝓕 b.val p) = 1 := by
  have h := b.val.integrable.fourierInv_fourier_eq (𝓕 b.val).integrable b.val.continuous.continuousAt
    (v := 0)
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, TwistedDiscrete.fourier_zero, b.zero] at h
  exact h

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  {B : Datum hG A} (S : Slice B) {f : AdelicGroupPoints F G → ℂ}

/-- The normalized test in split coordinates factors on almost every height fibre. -/
def Separates (f : AdelicGroupPoints F G → ℂ) : Prop :=
  ∀ᵐ g ∂S.measure, ∀ x, B.splitTest f (g, x) = B.splitTest f (g, 0) * b.val x

theorem transform (hs : b.Separates S f) :
    ∀ᵐ g ∂S.measure, ∀ p, heightFourier (B.splitTest f) p g =
      𝓕 b.val p * B.splitTest f (g, 0) := by
  filter_upwards [hs] with g hg
  intro p
  exact (congrArg (fun a : A → ℂ => 𝓕 a p) (funext hg)).trans
    (heightFourier_mul (fun y => B.splitTest f (y, 0)) b.val p g)

theorem regular (hs : b.Separates S f)
    (hi : Integrable (fun g => B.splitTest f (g, 0)) S.measure) : S.FourierRegular f := by
  constructor
  · refine (hi.mul_prod (𝓕 b.val).integrable).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (b.transform S hs)] with q hq
    exact (mul_comm _ _).trans (hq q.2).symm
  · filter_upwards [hs] with g hg
    rw [show (fun x => B.splitTest f (g, x)) = fun x => B.splitTest f (g, 0) * b.val x from
      funext hg]
    exact continuousAt_const.mul b.val.continuous.continuousAt

variable (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
    (hr : S.FourierRegular f) {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F G) E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (hz : ∀ x y, ρ (B.lift x) y = y)

theorem operator (hs : b.Separates S f) (p : A) :
    integratedOperator Measure.haar hρ hm (B.test f p) (B.integrable_test hf p) =
      𝓕 b.val p • S.operator hf hr hρ hm hz := by
  rw [S.integrated_eq hm hz hρ hf]
  ext y
  rw [heightTwistedOperator_apply, smul_apply, Slice.operator, integratedOperator_apply,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards [b.transform S hs] with g hg
  rw [hg p, mul_smul]

theorem compression (W : Submodule ℂ E) [CompleteSpace W] (U : E →L[ℂ] E)
    (hs : b.Separates S f) (p : A) :
    summandCompression W
      (integratedOperator Measure.haar hρ hm (B.test f p) (B.integrable_test hf p) ∘L U) =
      𝓕 b.val p • summandCompression W (S.operator hf hr hρ hm hz ∘L U) := by
  rw [b.operator S hf hr hρ hm hz hs p]
  simp only [summandCompression, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

theorem compression_trace (W : Submodule ℂ E) [CompleteSpace W] (U : E →L[ℂ] E)
    (hs : b.Separates S f) (ht : IsTraceClass (summandCompression W
      (S.operator hf hr hρ hm hz ∘L U))) :
    let T := fun p => summandCompression W
      (integratedOperator Measure.haar hρ hm (B.test f p) (B.integrable_test hf p) ∘L U)
    (∀ p, IsTraceClass (T p)) ∧ Integrable (fun p => operatorTrace (T p)) ∧
      (∫ p, operatorTrace (T p)) =
        operatorTrace (summandCompression W (S.operator hf hr hρ hm hz ∘L U)) := by
  dsimp only
  simp only [b.compression S hf hr hρ hm hz W U hs, operatorTrace_smul _ _ ht]
  exact ⟨fun _ => isTraceClass_smul _ _ ht, (𝓕 b.val).integrable.mul_const _,
    by rw [integral_mul_const, b.integral_fourier, one_mul]⟩

variable {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (s : Label F G hsmooth)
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
  (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
  (hP : ∀ l x y, P.ρP l (B.lift x) y = y)
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- A trace-class zero slice suffices on separated tests. -/
theorem coefficient_zero (hs : b.Separates S f)
    (ht : Operators.Traceable s L V B P (sliceDisc s L V B P hf S hr hθ hP)) :
    (∀ p, Operators.Traceable s L V B P (piDisc s L V B P hf p)) ∧
    IntegrableTraces s L V B P hf ∧
    coefficient s L V B P hf 0 = Operators.trace s L V B P (sliceDisc s L V B P hf S hr hθ hP) := by
  have hm := b.compression_trace S hf hr B.norm_action B.orbit (B.action_lift hθ)
    (mainSpace s L V B) B.U.toContinuousLinearEquiv.toContinuousLinearMap hs ht.1
  have hp (i : Σ l, RegularClass (levi l)) :=
    b.compression_trace S hf hr (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hP i.1)
      (selectedSpan ((selected s L V B P).selected i.1))
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap hs (ht.2 i)
  have hi : IntegrableTraces s L V B P hf := ⟨hm.2.1, fun i => (hp i).2.1⟩
  refine ⟨fun p => ⟨hm.1 p, fun i => (hp i).1 p⟩, hi, ?_⟩
  rw [(coefficient_zero_split s L V B P hf hi).2, Operators.trace]
  exact congrArg₂ (· + ·) hm.2.2 (Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (hp i).2.2)

end HeightProfile
end Langlands.TraceFormula.Ordinary
