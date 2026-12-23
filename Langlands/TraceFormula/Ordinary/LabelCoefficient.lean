import Langlands.TraceFormula.Ordinary.LabelSliceTrace

/-! # The ordinary normalized coefficient at zero for a single label -/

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

namespace AtZero

variable [IsAffineHom G.X.hom] {D : InductionData F G} {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G)
    (MulEquiv.refl (AdelicGroupPoints F G))}
  {C : StandardTermsGeometry D (MulEquiv.refl (AdelicGroupPoints F G)) 1 1 levi} (R : AtZero C)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F)) (s : Label F G hsmooth)
  (e : RealCharacterDual F G ≃L[ℝ] A) [MeasurableSpace A] [BorelSpace A]
  {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))

local notation "B" => untwistedDatum D.hG e

section ProperSlice

variable
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G))
    (MulEquiv.refl (AdelicGroupPoints F G)) 1 1
    (AdelicGroupPoints.rationalSubgroup F G) levi (fun l => (C.P l).Space) (fun i => (C.Q i).Space))
  (S : Slice (ordinaryDatum D.hG e)) (hr : S.FourierRegular f)
  (hz : ∀ l x y, P.ρP l ((ordinaryDatum D.hG e).lift x) y = y)
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

local notation "I₀" => Σ l, RegularClass (levi l)

private theorem coefficient_of_components
    (m : ℂ) (r : (I₀) → ℂ)
    (hm : FrequencyEstimate (fun p => mainOp s L V B hf p))
    (hp : ∀ i, FrequencyEstimate (fun p => (piDisc s L V B P hf p).proper i))
    (hmain : IsTraceClass (sliceDisc s L V B P hf S hr (fun _ h => h) hz).main ∧
      operatorTrace (sliceDisc s L V B P hf S hr (fun _ h => h) hz).main = m)
    (hproper : ∀ i : I₀,
      IsTraceClass (summandCompression
        (selectedSpan (s.parts L V (P.ρP i.1) (P.norm_ρP i.1)))
        (S.operator hf hr (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hz i.1) ∘L
          (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)) ∧
      operatorTrace (summandCompression
        (selectedSpan (s.parts L V (P.ρP i.1) (P.norm_ρP i.1)))
        (S.operator hf hr (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hz i.1) ∘L
          (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)) = r i) :
    IntegrableTraces s L V B P hf ∧
      NormalizedDiscrete.coefficient s L V B P hf 0 =
        m + ∑ i : I₀, ((levi i.1).coefficient i.2.val : ℂ) * r i := by
  have h (i : I₀) : IsTraceClass ((sliceDisc s L V B P hf S hr (fun _ h => h) hz).proper i) ∧
      operatorTrace ((sliceDisc s L V B P hf S hr (fun _ h => h) hz).proper i) = r i :=
    hproper i
  obtain ⟨hi, ht⟩ := coefficient_zero_eq_slice s L V B P hf S hr (fun _ h => h) hz hm hp
    ⟨hmain.1, fun i => (h i).1⟩
  refine ⟨hi, ht.trans (congrArg₂ (· + ·) hmain.2 ?_)⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (h i).2

end ProperSlice

variable (hr : (ordinaryDatum.normOneSlice D.hG e).FourierRegular f)

local notation "P₀" => R.full Measure.haar
local notation "dn" => ordinaryDatum.fibreHaar D.hG e
local notation "S" => labelClasses D.hG L V s
local notation "J" => R.family D.hG

variable (k : C_c(normOneSubgroup F G, ℂ))
  (hk : ∀ᵐ n ∂ordinaryDatum.fibreHaar D.hG e, f n.val = k n)
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- The ordinary normalized Fourier coefficient for one spectral label
evaluated at the zero of the real height space. -/
def labelCoefficient : ℂ := NormalizedDiscrete.coefficient s L V B P₀ hf 0

include hk hr

/-- Fourier inversion identifies the height-zero coefficient and the ordinary
trace of the label-selected family, with the same disintegrated Haar. -/
theorem coefficient_zero_eq_trace (he : (J).Estimated S dn k)
    (hm : FrequencyEstimate (fun p => mainOp s L V B hf p))
    (hp : ∀ i, FrequencyEstimate (fun p => (piDisc s L V B P₀ hf p).proper i)) :
    IntegrableTraces s L V B P₀ hf ∧
      NormalizedDiscrete.coefficient s L V B P₀ hf 0 = (J).trace S dn k := by
  have h := coefficient_of_components (C := C) L V s e hf P₀ (ordinaryDatum.normOneSlice D.hG e) hr
    (R.full_lift e)
    ((mainTerm D.hG).trace S dn k) (fun i => (R.properTerm i).trace S dn k) hm hp
    ⟨R.labelSlice_main_traceClass L V s e hf hr k hk he, R.labelSlice_main_trace L V s e hf hr k hk⟩
    (fun i => ⟨R.labelSlice_proper_traceClass L V s e hf hr k hk he i,
      R.labelSlice_proper_trace L V s e hf hr k hk i⟩)
  exact ⟨h.1, h.2.trans (R.trace D.hG S dn k).symm⟩

theorem labelCoefficient_eq_trace (he : (J).Estimated S dn k)
    (hm : FrequencyEstimate (fun p => mainOp s L V B hf p))
    (hp : ∀ i, FrequencyEstimate (fun p => (piDisc s L V B P₀ hf p).proper i)) :
    R.labelCoefficient L V s e hf = (J).trace S dn k :=
  (R.coefficient_zero_eq_trace L V s e hf hr k hk he hm hp).2

end AtZero

end Langlands.TraceFormula.Ordinary
