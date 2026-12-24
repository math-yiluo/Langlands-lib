import Langlands.TraceFormula.Ordinary.MeasuredGLTwo
import Langlands.TraceFormula.Ordinary.HeightExtension
import Langlands.TraceFormula.Ordinary.LabelSliceTrace

/-! # The normalized proper trace for rational GL₂ at each height frequency -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported FourierTransform SchwartzMap
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

universe u w

namespace AtZero

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [IsAffineHom G.X.hom] {D : InductionData F G} {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
      (MulEquiv.refl (AdelicGroupPoints F G))}
    {C : StandardTermsGeometry D (MulEquiv.refl (AdelicGroupPoints F G)) 1 1 levi} (R : AtZero C)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F)) (s : Label F G hsmooth)
    (e : RealCharacterDual F G ≃L[ℝ] A) [MeasurableSpace A] [BorelSpace A]
    (b : HeightProfile A) (k : C_c(normOneSubgroup F G, ℂ))

local notation "B₀" => untwistedDatum D.hG e
local notation "P₀" => R.full Measure.haar
local notation "dn" => ordinaryDatum.fibreHaar D.hG e
local notation "S" => labelClasses D.hG L V s
local notation "J" => R.family D.hG
local notation "hi" => b.integrable_extend D.hG e k
local notation "hr" => b.regular_extend D.hG e k
local notation "I₀" => Σ l, RegularClass (levi l)

private theorem smul_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T U : E →L[ℂ] E} {c r : ℂ}
    (h : U = c • T) (ht : IsTraceClass T ∧ operatorTrace T = r) :
    IsTraceClass U ∧ operatorTrace U = c * r := by
  rw [h, operatorTrace_smul _ _ ht.1, ht.2]
  exact ⟨isTraceClass_smul _ _ ht.1, rfl⟩

private theorem proper_frequency_aux
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G))
      (MulEquiv.refl (AdelicGroupPoints F G)) 1 1
      (AdelicGroupPoints.rationalSubgroup F G) levi (fun l => (C.P l).Space) (fun i => (C.Q i).Space))
    (hz : ∀ l x y, P.ρP l ((ordinaryDatum D.hG e).lift x) y = y) (i : I₀) (r : ℂ)
    (ht :
      let T := summandCompression (selectedSpan (s.parts L V (P.ρP i.1) (P.norm_ρP i.1)))
        ((ordinaryDatum.normOneSlice D.hG e).operator hi hr (P.norm_ρP i.1)
          (P.aestronglyMeasurable i.1) (hz i.1) ∘L
          (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)
      IsTraceClass T ∧ operatorTrace T = r) (p : A) :
    IsTraceClass ((piDisc s L V B₀ P hi p).proper i) ∧
      operatorTrace ((piDisc s L V B₀ P hi p).proper i) = 𝓕 b.val p * r := by
  have hh := b.compression (B := B₀) (ordinaryDatum.normOneSlice D.hG e) hi hr
    (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hz i.1)
    (selectedSpan (s.parts L V (P.ρP i.1) (P.norm_ρP i.1)))
    (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap (b.separates_extend D.hG e k) p
  exact smul_trace hh ht

/-- The Fourier comparison needs trace class only for the chosen index and label. -/
theorem heightProper_of_traceClass (i : I₀)
    (ht : IsTraceClass ((R.properTerm i).compression S dn k)) (p : A) :
    IsTraceClass ((piDisc s L V B₀ P₀ hi p).proper i) ∧
      operatorTrace ((piDisc s L V B₀ P₀ hi p).proper i) =
        𝓕 b.val p * (R.properTerm i).trace S dn k := by
  have hk : ∀ᵐ n ∂dn, b.extend D.hG e k n.val = k n :=
    Filter.Eventually.of_forall (b.extend_normOne D.hG e k)
  exact proper_frequency_aux (C := C) L V s e b k P₀ (R.full_lift e) i _
    ⟨(R.labelSlice_proper_traceClass_iff L V s e hi hr k hk i).mpr ht,
      R.labelSlice_proper_trace L V s e hi hr k hk i⟩ p

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- The trace of each proper compression has exactly the Fourier factor of the
height profile. The norm-one trace uses the same spectral label. -/
theorem heightProper_trace (he : (J).Estimated S dn k) (i : I₀) (p : A) :
    IsTraceClass ((piDisc s L V B₀ P₀ hi p).proper i) ∧
      operatorTrace ((piDisc s L V B₀ P₀ hi p).proper i) =
        𝓕 b.val p * (R.properTerm i).trace S dn k :=
  R.heightProper_of_traceClass L V s e b k i ((J).traceClass S dn k he (some i)) p

/-- The proper part of the normalized virtual trace for a height extension. -/
def properFrequency (p : A) : ℂ :=
  ∑ i : I₀, ((levi i.1).coefficient i.2.val : ℂ) *
    operatorTrace ((piDisc s L V B₀ P₀ hi p).proper i)

end AtZero

namespace MeasuredGLTwo

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (L : ∀ v : Langlands.Global.FinitePlace ℚ, OpenSubgroup (PlaceGroupPoints ℚ GLTwo.G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace ℚ)) (s : Label ℚ GLTwo.G (borels hF).D.hsmooth)
    (b : HeightProfile (EuclideanSpace ℝ (Fin n))) (k : C_c(normOneSubgroup ℚ GLTwo.G, ℂ))

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "h₀" => InductionData.hG (GLTwoBorels.D (borels hF))
local notation "dn" => ordinaryDatum.fibreHaar h₀ e
local notation "S" => labelClasses h₀ L V s

/-- At each frequency the entire proper part comes from the exchange. -/
theorem properFrequency_eq (he : (D₀).family.Estimated S dn k) (p : EuclideanSpace ℝ (Fin n)) :
    (D₀).terms.properFrequency L V s e b k p =
      1 / 4 * (𝓕 b.val p * ((D₀).terms.properTerm j₀).trace S dn k) := by
  unfold AtZero.properFrequency
  rw [proper_sum hF e hA hC frame]
  exact congrArg ((1 / 4 : ℂ) * ·) ((D₀).terms.heightProper_trace L V s e b k he j₀ p).2

/-- The proper contribution to the normalized coefficient at zero is independent
of the profile and uses the fibre Haar measure. -/
theorem integral_properFrequency (he : (D₀).family.Estimated S dn k) :
    Integrable ((D₀).terms.properFrequency L V s e b k) ∧
    (∫ p, (D₀).terms.properFrequency L V s e b k p) =
      1 / 4 * ((D₀).terms.properTerm j₀).trace S dn k := by
  have h := funext (properFrequency_eq hF e hA hC frame L V s b k he)
  rw [h]
  exact ⟨((𝓕 b.val).integrable.mul_const _).const_mul _,
    by rw [integral_const_mul, integral_mul_const, b.integral_fourier, one_mul]⟩

end MeasuredGLTwo
end Langlands.TraceFormula.Ordinary
