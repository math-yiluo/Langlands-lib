import Langlands.TraceFormula.Ordinary.GLTwoTerms
import Langlands.TraceFormula.Ordinary.Normalized
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSliceTrace
import Langlands.GroupScheme.GeneralLinearRelativeDimension
import Langlands.GroupScheme.Reductive.GeneralLinearIsConnectedReductiveProof

/-! # The two terms of the ordinary normalized GL₂ distribution -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.Ordinary.GLTwo

universe u v

variable (F : Type) [Field F]

instance affine : IsAffine (ambient F).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of F)

instance affineHom : IsAffineHom (ambient F).X.hom :=
  GeneralLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of F)

theorem reductive : IsConnectedReductive (ambient F) :=
  GeneralLinear.isConnectedReductiveStatement F (Fin 2)

instance smooth : Smooth (ambient F).X.hom := (reductive F).smooth

theorem dimension : SmoothOfRelativeDimension 4 (ambient F).X.hom := by
  simpa [Nat.card_eq_fintype_card] using
    GeneralLinear.smoothOfRelativeDimensionStatement (Fin 2) (CommRingCat.of F)

variable [NumberField F]

abbrev SpectralLabel := Label F (ambient F) (dimension F)

abbrev Level := ∀ v : Langlands.Global.FinitePlace F,
  OpenSubgroup (PlaceGroupPoints F (ambient F) (.inr v))

/-- The set of labels of radius `t`, as it occurs in `NormalizedDiscrete.atRadius`. -/
def radiusSet (labels : Set (SpectralLabel F))
    (radius : CanonicalInfinitesimalCharacter F (ambient F) (dimension F) → ℝ) (t : ℝ) :
    Set (SpectralLabel F) := {s | s ∈ labels ∧ radius s.ν = t}

variable (s : SpectralLabel F) (L : Level F) (V : Finset (Langlands.Global.FinitePlace F))
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (e : RealCharacterDual F (ambient F) ≃L[ℝ] A)
  {HP : Unit → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : Index F → Type v} [∀ i, NormedAddCommGroup (HQ i)] [∀ i, InnerProductSpace ℂ (HQ i)]
  [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F (ambient F)))
    (MulEquiv.refl _) 1 1 (AdelicGroupPoints.rationalSubgroup F (ambient F)) (family F) HP HQ)
  {f : AdelicGroupPoints F (ambient F) → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F (ambient F))))

/-- Expose the identity automorphism to typeclass inference on regular classes. -/
abbrev datum : Datum (reductive F) A :=
  { ordinaryDatum (reductive F) e with
    θ := MulEquiv.refl _
    ω := 1
    a := 1
    fixed := (ordinaryDatum (reductive F) e).fixed
    transform := (ordinaryDatum (reductive F) e).transform
    log_θ := (ordinaryDatum (reductive F) e).log_θ
    covariance := (ordinaryDatum (reductive F) e).covariance }

theorem datum_eq : datum F e = ordinaryDatum (reductive F) e := rfl

local notation "B" => datum F e

/-- The frequency-dependent proper term with the actual label selection. -/
def exchangeOp (p : A) :=
  exchangeCompression F (selected s L V B P) ((B).test f) ((B).integrable_test hf) p

theorem trace_piDisc_eq (p : A) :
    Operators.trace s L V B P (piDisc s L V B P hf p) =
      operatorTrace (mainOp s L V B hf p) +
        1 / 4 * operatorTrace (exchangeOp F s L V e P hf p) := by
  exact congrArg (operatorTrace (mainOp s L V B hf p) + ·)
    (remainder_eq F (selected s L V B P) ((B).test f) ((B).integrable_test hf) p)

theorem traceable_iff (p : A) : Operators.Traceable s L V B P (piDisc s L V B P hf p) ↔
    IsTraceClass (mainOp s L V B hf p) ∧ IsTraceClass (exchangeOp F s L V e P hf p) := by
  constructor
  · exact fun h => ⟨h.1, h.2 (index F)⟩
  · rintro ⟨hm, hp⟩
    refine ⟨hm, fun i => ?_⟩
    rw [index_eq F i]
    exact hp

variable [MeasurableSpace A] [BorelSpace A]

theorem coefficient_zero_eq
    (hm : Integrable (fun p => operatorTrace (mainOp s L V B hf p)))
    (hp : Integrable (fun p => operatorTrace (exchangeOp F s L V e P hf p))) :
    NormalizedDiscrete.coefficient s L V B P hf 0 =
      (∫ p, operatorTrace (mainOp s L V B hf p)) +
        1 / 4 * ∫ p, operatorTrace (exchangeOp F s L V e P hf p) := by
  rw [NormalizedDiscrete.coefficient_zero]
  simp_rw [trace_piDisc_eq]
  rw [integral_add hm (hp.const_mul _), integral_const_mul]

private theorem summable_integral {J : Type*} {a : J → A → ℂ}
    (h : AbsoluteTraces a) : Summable fun j => ∫ p, a j p := by
  exact h.2.of_norm_bounded fun j => norm_integral_le_integral_norm _

/-- The proper series and the main series converge separately, and the ordinary
normalized distribution is their weighted sum. -/
theorem atRadius_eq (labels : Set (SpectralLabel F))
    (radius : CanonicalInfinitesimalCharacter F (ambient F) (dimension F) → ℝ) (t : ℝ)
    (hm : AbsoluteTraces (fun (j : radiusSet F labels radius t) p =>
      operatorTrace (mainOp j.val L V B hf p)))
    (hp : AbsoluteTraces (fun (j : radiusSet F labels radius t) p =>
      operatorTrace (exchangeOp F j.val L V e P hf p))) :
    Summable (fun j : radiusSet F labels radius t => ∫ p, operatorTrace (mainOp j.val L V B hf p)) ∧
    Summable (fun j : radiusSet F labels radius t =>
      ∫ p, operatorTrace (exchangeOp F j.val L V e P hf p)) ∧
    atRadius L V B P hf labels radius t =
      (∑' j : radiusSet F labels radius t, ∫ p, operatorTrace (mainOp j.val L V B hf p)) +
      1 / 4 * ∑' j : radiusSet F labels radius t,
        ∫ p, operatorTrace (exchangeOp F j.val L V e P hf p) := by
  have sm := summable_integral hm
  have sp := summable_integral hp
  refine ⟨sm, sp, ?_⟩
  rw [← tsum_mul_left, ← sm.tsum_add (sp.mul_left _)]
  exact tsum_congr fun j => coefficient_zero_eq F j.val L V e P hf (hm.1 j) (hp.1 j)

/-- The same two summands on the zero fibre, with the Fourier and trace estimates
required to identify the integral with the slice trace. -/
theorem coefficient_zero_slice (S : Slice B) (hr : S.FourierRegular f)
    (hz : ∀ x y, P.ρP () ((B).lift x) y = y)
    (hm : FrequencyEstimate (fun p => mainOp s L V B hf p))
    (hp : FrequencyEstimate (fun p => exchangeOp F s L V e P hf p)) :
    let T := sliceDisc s L V B P hf S hr (fun _ h => h) (fun _ => hz)
    IsTraceClass T.main → IsTraceClass (T.proper (index F)) →
      NormalizedDiscrete.coefficient s L V B P hf 0 =
        operatorTrace T.main + 1 / 4 * operatorTrace (T.proper (index F)) := by
  intro T h₁ h₂
  have ht : Operators.Traceable s L V B P T := by
    refine ⟨h₁, fun i => ?_⟩
    rw [index_eq F i]
    exact h₂
  have hproper : ∀ i, FrequencyEstimate (fun p => (piDisc s L V B P hf p).proper i) := by
    intro i
    rw [index_eq F i]
    exact hp
  refine (coefficient_zero_eq_slice s L V B P hf S hr (fun _ h => h)
    (fun _ => hz) hm hproper ht).2.trans ?_
  exact congrArg (operatorTrace T.main + ·) (sum_index F fun i => operatorTrace (T.proper i))

end Langlands.TraceFormula.Ordinary.GLTwo
