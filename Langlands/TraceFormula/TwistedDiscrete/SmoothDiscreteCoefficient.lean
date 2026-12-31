import Langlands.TraceFormula.TwistedDiscrete.NormalizedCoefficientSupport
import Langlands.TraceFormula.TwistedDiscrete.RapidTraceSum

/-! # Smooth compactly supported normalized discrete coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped ContDiff CategoryTheory.MonObj RealInnerProductSpace FourierTransform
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

variable {labels : Set (Label F G hs)} (hd : DistinctLabels labels V)
  (hK : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)))
  (hL : ∀ x : AdelicGroupPoints F G, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p)

include hd hK hL in
/-- Rapid decay with summable constants for the selected traces of a single
counted representation, with an arbitrary bounded right factor. -/
theorem CountedDiscreteSpectrum.rapidTraces {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E} (R : CountedDiscreteSpectrum hs ρ)
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (h : ∀ x y, ρ (B.lift x) y = y) (U : E →L[ℂ] E) :
    RapidTraces (fun (j : labels) p => operatorTrace (boundedTest hρ hm U f B
      (fun i : labels => selectedSpan (i.val.parts L V ρ hρ)) j p)) := by
  obtain ⟨S⟩ := nonempty_slice B
  obtain ⟨K, hk, hf⟩ := f.exists_level
  obtain ⟨Q⟩ := R.rows hρ B L V hd hK hL hk
  exact (Q.boundedTest_bound hρ hm U (finiteLevel_compact hk) f hf S h).rapidTraces
    ((S.rapidMajorant_frequencyMass hs _).mul_const (norm_nonneg U))

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
  (R₀ : CountedDiscreteSpectrum hs B.action)
  (R₁ : ∀ l, CountedDiscreteSpectrum hs (P.ρP l))

/-- The scalar frequency trace before inversion, including the weighted proper
regular classes. -/
def discreteTrace (p : A) : ℂ := Operators.trace s L V B P (piDisc s L V B P f.integrable p)

theorem coefficient_eq_fourierInv :
    coefficient s L V B P f.integrable = 𝓕⁻ (discreteTrace s L V B P f) := by
  funext X
  rw [Real.fourierInv_eq]
  simp only [coefficient, discreteTrace, Circle.smul_def, smul_eq_mul, real_inner_comm X]

include hθ hz hd hK hL R₀ R₁ in
/-- All orders of rapid decay, with summable constants across labels for each
order, on the full virtual trace. -/
theorem rapidTraces_of_countedSpectrum :
    RapidTraces (fun j : labels => discreteTrace j.val L V B P f) := by
  have hm := R₀.rapidTraces L V B f hd hK hL B.norm_action B.orbit (B.action_lift hθ)
    B.U.toContinuousLinearEquiv.toContinuousLinearMap
  have hp := fun i : Σ l, RegularClass (levi l) =>
    (R₁ i.1).rapidTraces L V B f hd hK hL (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
      (hz i.1) (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap
  exact hm.weighted hp (fun i => ((levi i.1).coefficient i.2.val : ℂ))

include hθ hz hd hK hL R₀ R₁ in
/-- The individual coefficients and their whole sum are smooth compactly
supported functions of height. The sum is the inverse transform of the total
virtual trace. -/
theorem smooth_discrete_coefficient :
    (∀ j : labels, ContDiff ℝ ∞ (coefficient j.val L V B P f.integrable) ∧
      HasCompactSupport (coefficient j.val L V B P f.integrable)) ∧
    let C := fun X => ∑' j : labels, coefficient j.val L V B P f.integrable X
    ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧
      C = 𝓕⁻ (RapidTraces.total (fun j : labels => discreteTrace j.val L V B P f)) := by
  have ht := rapidTraces_of_countedSpectrum L V B P f hθ hz hd hK hL R₀ R₁
  have hm := R₀.selectedFibreEstimate L V hd hK hL B B.norm_action B.orbit (B.action_lift hθ)
  have hp := fun l => (R₁ l).selectedFibreEstimate L V hd hK hL B
    (P.norm_ρP l) (P.aestronglyMeasurable l) (hz l)
  refine ⟨fun j => ⟨?_, HasCompactSupport.of_support_subset_isCompact (B.isCompact_heightSupport f)
    (support_coefficient_subset L V B P f hθ hz hm hp j)⟩, ?_,
    (coefficient_sum L V B P f hθ hz hm hp).2.2.2, ?_⟩
  · rw [coefficient_eq_fourierInv]
    exact ht.contDiff_fourierInv j
  · simp_rw [coefficient_eq_fourierInv]
    exact ht.contDiff_sum
  · funext X
    simp_rw [coefficient_eq_fourierInv]
    exact (ht.fourierInv_total X).symm

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
