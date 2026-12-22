import Langlands.TraceFormula.Ordinary.LabelInflation
import Langlands.TraceFormula.Ordinary.MainTermSlice

/-! # Ordinary and adelic compressions for a single spectral label -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

universe u w

section Compression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U W : Submodule ℂ E} [CompleteSpace U] [CompleteSpace W]

/-- Equality of subspaces and of endomorphisms on them. The operator types
refer to the respective subspaces before the identification. -/
def SameCompression (A : U →L[ℂ] U) (B : W →L[ℂ] W) : Prop := U = W ∧ HEq A B

omit [CompleteSpace E] in
theorem SameCompression.trace {A : U →L[ℂ] U} {B : W →L[ℂ] W} (h : SameCompression A B) :
    operatorTrace A = operatorTrace B := by
  obtain ⟨rfl, he⟩ := h
  exact congrArg operatorTrace (eq_of_heq he)

omit [CompleteSpace E] in
theorem SameCompression.traceClass {A : U →L[ℂ] U} {B : W →L[ℂ] W} (h : SameCompression A B) :
    IsTraceClass A ↔ IsTraceClass B := by
  obtain ⟨rfl, he⟩ := h
  exact (congrArg IsTraceClass (eq_of_heq he)).to_iff

omit [CompleteSpace E] in
theorem sameCompression_of_eq {A B : E →L[ℂ] E} (h : U = W) (he : A = B) :
    SameCompression (summandCompression U A) (summandCompression W B) := by
  subst W B
  exact ⟨rfl, HEq.rfl⟩

end Compression

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hG : IsConnectedReductive G)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F)) (s : Label F G hsmooth)
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (e : RealCharacterDual F G ≃L[ℝ] A)

local notation "Ad" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G

/-- The set of norm-one classes for the normalized label. -/
def labelClasses : Set (UnitaryClass.{0,0} N) := {π | π.HasLabel hG L V s}

theorem mainTerm.labelSpace :
    mainSpace s L V (ordinaryDatum hG e) =
      selectedSpan ((mainTerm hG).parts (labelClasses hG L V s)) := by
  refine (mainTerm hG).selectedSpan_of_projection hG L V s (ordinaryDatum hG e).action
    (ordinaryDatum hG e).norm_action ?_
  intro g x
  rw [ordinaryDatum.action]
  exact mainTerm.action_projection hG g x

variable [MeasurableSpace A] [BorelSpace A] {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))

local notation "dn" => ordinaryDatum.fibreHaar hG e

theorem mainTerm.labelCompression (hr : (ordinaryDatum.normOneSlice hG e).FourierRegular f)
    (k : C_c(N, ℂ)) (hk : ∀ᵐ n ∂dn, f n.val = k n) :
    SameCompression
      (summandCompression (mainSpace s L V (ordinaryDatum hG e)) (mainTerm.sliceMain hG e hf hr))
      ((mainTerm hG).compression (labelClasses hG L V s) dn k) := by
  exact @sameCompression_of_eq _ _ _ _ _ (mainSpace.completeSpace s L V (ordinaryDatum hG e))
    (selectedSpan.completeSpace ((mainTerm hG).parts (labelClasses hG L V s)))
    _ _ (mainTerm.labelSpace hG L V s e) (mainTerm.sliceMain_eq hG e hf hr k hk)

namespace AtZero

variable [IsAffineHom G.X.hom] {D : InductionData F G} {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
    (MulEquiv.refl (AdelicGroupPoints F G))}
  {C : StandardTermsGeometry D (MulEquiv.refl _) 1 1 levi} (R : AtZero C)
  (i : Σ l, RegularClass (levi l))

local notation "P₀" => R.full Measure.haar
local notation "dg" => ordinaryDatum.fibreHaar D.hG e

theorem action_projection (g : Ad) (x : (C.P i.1).Space) :
    (R.properTerm i).ρ (canonicalNormOneProjection D.hG g) x = (P₀).ρP i.1 g x := by
  refine (R.action i _ x).trans ((normOneInduced_projection (R.source i.1) g x).trans ?_)
  change (R.source i.1).ρ g x = characterTwist (R.source i.1).ρ 1 g x
  simp [characterTwist_apply]

theorem labelSpace :
    selectedSpan (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)) =
      selectedSpan ((R.properTerm i).parts (labelClasses D.hG L V s)) :=
  (R.properTerm i).selectedSpan_of_projection D.hG L V s ((P₀).ρP i.1)
    ((P₀).norm_ρP i.1) (R.action_projection i)

theorem labelCompression (hr : (ordinaryDatum.normOneSlice D.hG e).FourierRegular f)
    (k : C_c(N, ℂ)) (hk : ∀ᵐ n ∂dg, f n.val = k n) :
    SameCompression
      (summandCompression (selectedSpan (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
        (R.sliceProper e hf hr i))
      ((R.properTerm i).compression (labelClasses D.hG L V s) dg k) := by
  exact @sameCompression_of_eq _ _ _ _ _
    (selectedSpan.completeSpace (s.parts L V ((P₀).ρP i.1) ((P₀).norm_ρP i.1)))
    (selectedSpan.completeSpace ((R.properTerm i).parts (labelClasses D.hG L V s)))
    _ _ (R.labelSpace L V s i) (R.sliceProper_eq e hf hr i k hk)

end AtZero

end Langlands.TraceFormula.Ordinary
