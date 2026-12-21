import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.Analysis.TraceNormBoundsStatement

/-! # Integrated trace bounds across spectral labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w

section Bounds

variable {J : Type*} {X : Type*} [MeasureSpace X]

/-- An integrable scalar trace in each block with summable absolute integrals. -/
def AbsoluteTraces (t : J → X → ℂ) : Prop :=
  (∀ j, Integrable (t j)) ∧ Summable (fun j => ∫ p, ‖t j p‖)

/-- Integrable majorants for the trace norms, with summable integrals across blocks.
The spaces of the operators may depend on the block. -/
def TraceNormEstimate {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    (T : ∀ j, X → E j →L[ℂ] E j) : Prop :=
  (∀ j, AEStronglyMeasurable (fun p => operatorTrace (T j p)) volume) ∧
  (∀ j p, IsTraceClass (T j p)) ∧
  ∃ g : J → X → ℝ, (∀ j, Integrable (g j)) ∧ (Summable fun j => ∫ p, g j p) ∧
    ∀ j, ∀ᵐ p, ∀ (s : Set (E j)) (b : HilbertBasis s ℂ (E j)), traceNormIn b (T j p) ≤ g j p

theorem TraceNormEstimate.absolute {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    {T : ∀ j, X → E j →L[ℂ] E j} (hT : TraceNormEstimate T)
    (hn : TraceNormBoundsStatement.{v,v,0,0,0}) :
    AbsoluteTraces (fun j p => operatorTrace (T j p)) := by
  obtain ⟨hm, ht, g, hg, hs, hle⟩ := hT
  have h (j : J) : ∀ᵐ p, ‖operatorTrace (T j p)‖ ≤ g j p := by
    filter_upwards [hle j] with p hp
    obtain ⟨s, b, _⟩ := ht j p
    obtain ⟨h₁, h₂, _⟩ := (hn (E j) s b (T j p)).1 (ht j p)
    exact h₁.trans (h₂.trans (hp s b))
  have hi (j : J) := (hg j).mono' (hm j) (h j)
  exact ⟨hi, hs.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
    (fun j => integral_mono_ae (hi j).norm (hg j) (h j))⟩

/-- Finite virtual sums preserve absolute convergence, with the absolute value
of each coefficient charged only to its own term. -/
theorem AbsoluteTraces.weighted {I : Type*} [Fintype I] {t : J → X → ℂ}
    {r : I → J → X → ℂ} (ht : AbsoluteTraces t) (hr : ∀ i, AbsoluteTraces (r i))
    (c : I → ℂ) : AbsoluteTraces (fun j p => t j p + ∑ i, c i * r i j p) := by
  have hi (j : J) : Integrable (fun p => t j p + ∑ i, c i * r i j p) :=
    (ht.1 j).add (integrable_finsetSum _ fun i _ => ((hr i).1 j).const_mul (c i))
  have hs : Summable (fun j => (∫ p, ‖t j p‖) + ∑ i, ‖c i‖ * ∫ p, ‖r i j p‖) :=
    ht.2.add (summable_sum (s := Finset.univ) fun i _ => (hr i).2.mul_left ‖c i‖)
  refine ⟨hi, hs.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) fun j => ?_⟩
  have hm (i : I) : Integrable (fun p => ‖c i‖ * ‖r i j p‖) :=
    ((hr i).1 j).norm.const_mul _
  calc
    _ ≤ ∫ p, ‖t j p‖ + ∑ i, ‖c i‖ * ‖r i j p‖ := by
      apply integral_mono (hi j).norm ((ht.1 j).norm.add (integrable_finsetSum _ fun i _ => hm i))
      intro p
      apply (norm_add_le _ _).trans
      apply add_le_add le_rfl
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset I) (fun i => c i * r i j p)
    _ = _ := by
      rw [integral_add (ht.1 j).norm (integrable_finsetSum _ fun i _ => hm i),
        integral_finsetSum _ fun i _ => hm i]
      simp_rw [integral_const_mul]

end Bounds

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (labels : Set (Label F G hsmooth))
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))
variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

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
variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
variable [MeasurableSpace A] [BorelSpace A]

/-- The label estimate before restricting the radius. A label consists of one
infinitesimal character and one representative for its away eigenvalues. -/
def LabelTraceBound : Prop :=
  (∀ s ∈ labels, IntegrableTraces s L V B P hf) ∧
  Summable (fun j : labels =>
    ∫ p, ‖Operators.trace j.val L V B P (piDisc j.val L V B P hf p)‖)

/-- It suffices to estimate the actual main and proper compressions separately. -/
theorem labelTraceBound_of_components
    (hm : AbsoluteTraces (fun (j : labels) p => operatorTrace (mainOp j.val L V B hf p)))
    (hp : ∀ i, AbsoluteTraces (fun (j : labels) p =>
      operatorTrace ((piDisc j.val L V B P hf p).proper i))) :
    LabelTraceBound labels L V B P hf := by
  refine ⟨fun s hs => ⟨hm.1 ⟨s, hs⟩, fun i => (hp i).1 ⟨s, hs⟩⟩, ?_⟩
  exact (hm.weighted hp (fun i => ((levi i.1).coefficient i.2.val : ℂ))).2

/-- Apply trace-norm domination in each of the two Hilbert space universes. -/
theorem labelTraceBound_of_traceNorm
    (h₀ : TraceNormBoundsStatement.{0,0,0,0,0}) (hv : TraceNormBoundsStatement.{v,v,0,0,0})
    (hm : TraceNormEstimate (fun (j : labels) p => mainOp j.val L V B hf p))
    (hp : ∀ i, TraceNormEstimate (fun (j : labels) p => (piDisc j.val L V B P hf p).proper i)) :
    LabelTraceBound labels L V B P hf :=
  labelTraceBound_of_components labels L V B P hf (hm.absolute h₀) fun i => (hp i).absolute hv

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
