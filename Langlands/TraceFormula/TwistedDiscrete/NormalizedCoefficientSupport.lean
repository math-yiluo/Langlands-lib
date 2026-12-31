import Langlands.TraceFormula.TwistedDiscrete.NormalizedFibreCoefficient
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # A common compact height support and uniform sums of discrete coefficients -/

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

omit [MeasurableSpace A] [BorelSpace A] in
/-- The image of the topological support under the shifted, projected height. -/
def Datum.heightSupport : Set A := B.height '' tsupport f.val

omit [MeasurableSpace A] [BorelSpace A] in
theorem Datum.isCompact_heightSupport : IsCompact (B.heightSupport f) :=
  f.property.2.1.isCompact.image (B.project.continuous.comp
    (continuous_const.add (continuous_characterLog F G)))

theorem Slice.splitTest_eq_zero {X : A} (hx : X ∉ B.heightSupport f) :
    ∀ᵐ g ∂S.measure, B.splitTest f.val (g, X) = 0 := by
  filter_upwards [S.zero] with g hg
  have h : f.val (g * B.lift X) = 0 := by
    by_contra hn
    exact hx ⟨g * B.lift X, subset_tsupport _ hn, by rw [B.height_mul_lift, hg, zero_add]⟩
  simp [Datum.splitTest, h]

variable {B} in
theorem Slice.fibreTest_eq_zero {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F G) E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (U : E →L[ℂ] E) (h : ∀ x y, ρ (B.lift x) y = y)
    {J : Type*} (W : J → Submodule ℂ E) [∀ j, CompleteSpace (W j)] (j : J)
    {X : A} (hx : X ∉ B.heightSupport f) : S.fibreTest hρ hm U f h hs W j X = 0 := by
  have he : integratedOperator S.measure hρ (S.orbit hm h)
      (fun g => B.splitTest f.val (g, X)) (S.integrable_fibre f hs X) = 0 := by
    ext y
    rw [integratedOperator_apply, zero_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [S.splitTest_eq_zero B f hx] with g hg
    simp only [hg, zero_smul, Pi.zero_apply]
  simp [fibreTest, he, summandCompression]

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

theorem trace_fibreDisc_eq_zero {X : A} (hx : X ∉ B.heightSupport f) :
    Operators.trace s L V B P (fibreDisc s L V B P f S hθ hz X) = 0 := by
  have hm : (fibreDisc s L V B P f S hθ hz X).main = 0 :=
    Slice.fibreTest_eq_zero (hs := hs) f S B.norm_action B.orbit
      B.U.toContinuousLinearEquiv.toContinuousLinearMap (B.action_lift hθ)
      (fun j : Label F G hs => mainSpace j L V B) s hx
  have hp (i : Σ l, RegularClass (levi l)) : (fibreDisc s L V B P f S hθ hz X).proper i = 0 :=
    Slice.fibreTest_eq_zero (hs := hs) f S (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap (hz i.1)
      (fun j : Label F G hs => selectedSpan ((selected j L V B P).selected i.1)) s hx
  simp only [Operators.trace, hm, hp, operatorTrace_zero, mul_zero, Finset.sum_const_zero, add_zero]

theorem continuous_coefficient (hi : IntegrableTraces s L V B P f.integrable) :
    Continuous (coefficient s L V B P f.integrable) := by
  have ht := (coefficient_zero_split s L V B P f.integrable hi).1
  unfold coefficient
  refine continuous_of_dominated (fun X =>
    (integrable_coefficient s L V B P f.integrable hi X).aestronglyMeasurable)
    (fun X => Eventually.of_forall fun p => ?_) ht.norm (Eventually.of_forall fun p => ?_)
  · simp only [norm_mul, Circle.norm_coe, one_mul, le_refl]
  · fun_prop

theorem norm_coefficient_le (X : A) : ‖coefficient s L V B P f.integrable X‖ ≤
    ∫ p, ‖Operators.trace s L V B P (piDisc s L V B P f.integrable p)‖ := by
  unfold coefficient
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, Circle.norm_coe, one_mul, le_refl]

variable {labels : Set (Label F G hs)}
  (hmain : SelectedFibreEstimate L V B labels B.norm_action B.orbit (B.action_lift hθ))
  (hproper : ∀ l, SelectedFibreEstimate L V B labels (P.norm_ρP l)
    (P.aestronglyMeasurable l) (hz l))

include hmain hproper in
/-- The same compact set works for all labels, including proper terms. -/
theorem support_coefficient_subset (j : labels) :
    Function.support (coefficient j.val L V B P f.integrable) ⊆ B.heightSupport f := by
  obtain ⟨S⟩ := nonempty_slice B
  intro X hX
  by_contra hx
  apply hX
  rw [((coefficient_eq_fibre L V B P f S hθ hz hmain hproper).2 j).2 X |>.2]
  exact trace_fibreDisc_eq_zero j.val L V B P f S hθ hz hx

include hmain hproper in
/-- Summation over arbitrary label sets converges absolutely at each height and
uniformly in height. The resulting function is continuous and compactly supported. -/
theorem coefficient_sum :
    let c := fun j : labels => coefficient j.val L V B P f.integrable
    (∀ X, Summable (fun j => ‖c j X‖)) ∧
    TendstoUniformly (fun t : Finset labels => fun X => ∑ j ∈ t, c j X)
      (fun X => ∑' j, c j X) atTop ∧
    Continuous (fun X => ∑' j, c j X) ∧
    HasCompactSupport (fun X => ∑' j, c j X) := by
  intro c
  obtain ⟨S⟩ := nonempty_slice B
  have hl := (coefficient_eq_fibre L V B P f S hθ hz hmain hproper).1
  have hb := fun (j : labels) => norm_coefficient_le j.val L V B P f
  refine ⟨fun X => hl.2.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hb j X),
    tendstoUniformly_tsum hl.2 hb,
    continuous_tsum (fun j => continuous_coefficient j.val L V B P f (hl.1 _ j.property)) hl.2 hb,
    HasCompactSupport.of_support_subset_isCompact (B.isCompact_heightSupport f) ?_⟩
  intro X hX
  by_contra hx
  apply hX
  trans ∑' _ : labels, (0 : ℂ)
  · refine tsum_congr fun j => ?_
    by_contra hn
    exact hx (support_coefficient_subset L V B P f hθ hz hmain hproper j hn)
  · exact tsum_zero

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
