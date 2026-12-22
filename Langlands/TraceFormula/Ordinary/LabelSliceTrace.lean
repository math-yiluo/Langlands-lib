import Langlands.TraceFormula.Ordinary.LabelCompression
import Langlands.TraceFormula.Ordinary.WeylFamily

/-! # Traces on the ordinary zero fibre for a single label -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

universe u w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- The ordinary datum with identity twisting visible to instance inference
for the index of regular classes. -/
abbrev untwistedDatum (hG : IsConnectedReductive G) (e : RealCharacterDual F G ≃L[ℝ] A) :
    Datum hG A :=
  { ordinaryDatum hG e with
    θ := MulEquiv.refl _
    ω := 1
    a := 1
    fixed := (ordinaryDatum hG e).fixed
    transform := (ordinaryDatum hG e).transform
    log_θ := (ordinaryDatum hG e).log_θ
    covariance := (ordinaryDatum hG e).covariance }

private theorem traceClass_of_term {H : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [IsTopologicalGroup H]
    (J : TraceFamily.{0,0,w} H) (S : Set (UnitaryClass.{0,0} H))
    (dg : Measure H) [IsFiniteMeasureOnCompacts dg] [Measure.IsMulLeftInvariant dg]
    (k : C_c(H, ℂ)) (he : J.Estimated S dg k) (o : J.ι) (T : TraceTerm.{0,0} H)
    (ht : J.term o = T) : IsTraceClass (T.compression S dg k) := by
  subst T
  exact J.traceClass S dg k he o

namespace AtZero

variable [IsAffineHom G.X.hom] {D : InductionData F G} {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
    (MulEquiv.refl (AdelicGroupPoints F G))}
  {C : StandardTermsGeometry D (MulEquiv.refl _) 1 1 levi} (R : AtZero C)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F)) (s : Label F G hsmooth)
  (e : RealCharacterDual F G ≃L[ℝ] A) [MeasurableSpace A] [BorelSpace A]
  {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
  (hr : (ordinaryDatum.normOneSlice D.hG e).FourierRegular f)

local notation "B" => untwistedDatum D.hG e
local notation "P₀" => R.full Measure.haar
local notation "dn" => ordinaryDatum.fibreHaar D.hG e
local notation "S" => labelClasses D.hG L V s
local notation "J" => R.family D.hG

/-- All ordinary components of the normalized slice with the selection for `s`. -/
abbrev labelSlice : Operators s L V B P₀ :=
  sliceDisc s L V B P₀ hf (ordinaryDatum.normOneSlice D.hG e) hr (fun _ h => h) (R.full_lift e)

variable (k : C_c(normOneSubgroup F G, ℂ))
  (hk : ∀ᵐ n ∂ordinaryDatum.fibreHaar D.hG e, f n.val = k n)
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

include hk hr

omit [Fintype κ] [∀ l, Fintype (RegularClass (levi l))] in
theorem labelSlice_main_trace :
    operatorTrace (R.labelSlice L V s e hf hr).main = (mainTerm D.hG).trace S dn k :=
  (@SameCompression.trace _ _ _ _ _
    (mainSpace.completeSpace s L V (ordinaryDatum D.hG e))
    (selectedSpan.completeSpace ((mainTerm D.hG).parts S)) _ _
    (mainTerm.labelCompression D.hG L V s e hf hr k hk))

omit [Fintype κ] [∀ l, Fintype (RegularClass (levi l))] in
theorem labelSlice_proper_trace (i : Σ l, RegularClass (levi l)) :
    operatorTrace (summandCompression
      (selectedSpan (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
      (R.sliceProper e hf hr i)) = (R.properTerm i).trace S dn k := by
  have h := @SameCompression.trace _ _ _ _ _
    (selectedSpan.completeSpace (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
    (selectedSpan.completeSpace ((R.properTerm i).parts S)) _ _
    (R.labelCompression L V s e hf i hr k hk)
  exact h

omit [Fintype κ] [∀ l, Fintype (RegularClass (levi l))] in
theorem labelSlice_proper_traceClass_iff (i : Σ l, RegularClass (levi l)) :
    IsTraceClass (summandCompression
      (selectedSpan (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
      (R.sliceProper e hf hr i)) ↔ IsTraceClass ((R.properTerm i).compression S dn k) := by
  have h := @SameCompression.traceClass _ _ _ _ _
    (selectedSpan.completeSpace (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
    (selectedSpan.completeSpace ((R.properTerm i).parts S)) _ _
    (R.labelCompression L V s e hf i hr k hk)
  exact h

theorem labelSlice_main_traceClass (he : (J).Estimated S dn k) :
    IsTraceClass (R.labelSlice L V s e hf hr).main :=
  (@SameCompression.traceClass _ _ _ _ _
    (mainSpace.completeSpace s L V (ordinaryDatum D.hG e))
    (selectedSpan.completeSpace ((mainTerm D.hG).parts S)) _ _
    (mainTerm.labelCompression D.hG L V s e hf hr k hk)).mpr
      (traceClass_of_term J S dn k he none (mainTerm D.hG) rfl)

theorem labelSlice_proper_traceClass (he : (J).Estimated S dn k)
    (i : Σ l, RegularClass (levi l)) :
    IsTraceClass (summandCompression
      (selectedSpan (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
      (R.sliceProper e hf hr i)) :=
  (R.labelSlice_proper_traceClass_iff L V s e hf hr k hk i).mpr
    (traceClass_of_term J S dn k he (some i) (R.properTerm i) rfl)

end AtZero

end Langlands.TraceFormula.Ordinary
