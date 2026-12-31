import Langlands.TraceFormula.TwistedDiscrete.ProperFibreInversion

/-! # The normalized discrete coefficient on every height fibre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom}
  (s : Label F G hs)
  (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (V : Finset (Langlands.Global.FinitePlace F))
  {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  (B : Datum hG A) {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
  (f : CompactTest F G) (S : Slice B)
  (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
  (hz : ∀ l x y, P.ρP l (B.lift x) y = y)

/-- The selected virtual operator on the fibre at height `X`, with the same
proper regular classes and twisting operators as `piDisc`. -/
def fibreDisc (X : A) : Operators s L V B P where
  main := S.fibreTest B.norm_action B.orbit B.U.toContinuousLinearEquiv.toContinuousLinearMap
    f (B.action_lift hθ) hs (fun j : Label F G hs => mainSpace j L V B) s X
  proper i := S.fibreTest (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
    (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap f (hz i.1) hs
    (fun j : Label F G hs => selectedSpan ((selected j L V B P).selected i.1)) s X

theorem fibreDisc_zero (hr : S.FourierRegular f.val) :
    fibreDisc s L V B P f S hθ hz 0 = sliceDisc s L V B P f.integrable S hr hθ hz := rfl

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- Combine Fourier inversion component by component. -/
theorem coefficient_eq_of_components (X : A) (Z : Operators s L V B P)
    (hi : IntegrableTraces s L V B P f.integrable)
    (hm : (∫ p, (𝐞 ⟪X, p⟫ : ℂ) * operatorTrace (mainOp s L V B f.integrable p)) =
      operatorTrace Z.main)
    (hp : ∀ i, (∫ p, (𝐞 ⟪X, p⟫ : ℂ) *
      operatorTrace ((piDisc s L V B P f.integrable p).proper i)) = operatorTrace (Z.proper i)) :
    coefficient s L V B P f.integrable X = Operators.trace s L V B P Z := by
  let φ := fun p => (𝐞 ⟪X, p⟫ : ℂ)
  have hc : Continuous φ := by unfold φ; fun_prop
  have hb : ∀ᵐ p, ‖φ p‖ ≤ 1 := Eventually.of_forall fun p => (Circle.norm_coe _).le
  obtain ⟨hi', he⟩ := integral_weighted_sum
    (fun i : Σ l, RegularClass (levi l) => ((levi i.1).coefficient i.2.val : ℂ))
    (fun i p => φ p * operatorTrace ((piDisc s L V B P f.integrable p).proper i))
    (fun i => operatorTrace (Z.proper i))
    (fun i => (hi.2 i).bdd_mul hc.aestronglyMeasurable hb) hp
  unfold coefficient
  trans ∫ p, φ p * operatorTrace (mainOp s L V B f.integrable p) +
    ∑ i : Σ l, RegularClass (levi l), ((levi i.1).coefficient i.2.val : ℂ) *
      (φ p * operatorTrace ((piDisc s L V B P f.integrable p).proper i))
  · apply integral_congr_ae
    filter_upwards with p
    rw [Operators.trace, mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
  rw [integral_add (hi.1.bdd_mul hc.aestronglyMeasurable hb) hi', he]
  exact congrArg (· + _) hm

variable {labels : Set (Label F G hs)}
  (hmain : SelectedFibreEstimate L V B labels B.norm_action B.orbit (B.action_lift hθ))
  (hproper : ∀ l, SelectedFibreEstimate L V B labels (P.norm_ρP l)
    (P.aestronglyMeasurable l) (hz l))

include hmain hproper in
/-- All heights and frequency parameters, with absolute integration over labels.
The finite virtual sum retains every proper coefficient exactly once. -/
theorem coefficient_eq_fibre :
    LabelTraceBound labels L V B P f.integrable ∧
      ∀ j : labels, (∀ p, Operators.Traceable j.val L V B P (piDisc j.val L V B P f.integrable p)) ∧
      ∀ X, Operators.Traceable j.val L V B P (fibreDisc j.val L V B P f S hθ hz X) ∧
        coefficient j.val L V B P f.integrable X =
          Operators.trace j.val L V B P (fibreDisc j.val L V B P f S hθ hz X) := by
  obtain ⟨_, _, _, _, _, _, hm⟩ := hmain f S
  have m := hm B.U.toContinuousLinearEquiv.toContinuousLinearMap
  have aux (i : Σ l, RegularClass (levi l)) := by
    exact ((hproper i.1 f S).choose_spec.choose_spec.2.2.2.2
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)
  have hl := labelTraceBound_of_components labels L V B P f.integrable m.2.1 (fun i => (aux i).2.1)
  refine ⟨hl, fun j => ⟨fun p => ⟨m.1.2.1 j p, fun i => (aux i).1.2.1 j p⟩, fun X => ?_⟩⟩
  exact ⟨⟨(m.2.2.2 j X).1, fun i => ((aux i).2.2.2 j X).1⟩,
    coefficient_eq_of_components j.val L V B P f X _ (hl.1 _ j.property)
      (m.2.2.2 j X).2.2 (fun i => ((aux i).2.2.2 j X).2.2)⟩

include hθ hz in
/-- Specialize directly to a counted spectrum on each normalized space. -/
theorem coefficient_eq_fibre_of_countedSpectrum
    (hd : DistinctLabels labels V)
    (hK : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)))
    (hL : ∀ x : AdelicGroupPoints F G, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p)
    (R₀ : CountedDiscreteSpectrum hs B.action)
    (R₁ : ∀ l, CountedDiscreteSpectrum hs (P.ρP l)) :
    LabelTraceBound labels L V B P f.integrable ∧
      ∀ j : labels, (∀ p, Operators.Traceable j.val L V B P (piDisc j.val L V B P f.integrable p)) ∧
      ∀ X, Operators.Traceable j.val L V B P (fibreDisc j.val L V B P f S hθ hz X) ∧
        coefficient j.val L V B P f.integrable X =
          Operators.trace j.val L V B P (fibreDisc j.val L V B P f S hθ hz X) :=
  coefficient_eq_fibre L V B P f S hθ hz
    (R₀.selectedFibreEstimate L V hd hK hL B _ _ _)
    (fun l => (R₁ l).selectedFibreEstimate L V hd hK hL B _ _ _)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
