import Langlands.TraceFormula.Ordinary.HeightExtension
import Langlands.TraceFormula.Ordinary.LabelSliceTrace

/-! # Normalized coefficients of height extensions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.AtZero

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete

universe u w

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
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

local notation "B₀" => untwistedDatum D.hG e
local notation "P₀" => R.full Measure.haar
local notation "dn" => ordinaryDatum.fibreHaar D.hG e
local notation "S" => labelClasses D.hG L V s
local notation "J" => R.family D.hG
local notation "hi" => b.integrable_extend D.hG e k
local notation "hr" => b.regular_extend D.hG e k

/-- The actual normalized Fourier coefficient at height zero for a height extension. -/
def heightCoefficient : ℂ := NormalizedDiscrete.coefficient s L V B₀ P₀ hi 0

private theorem sum_components
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G))
      (MulEquiv.refl (AdelicGroupPoints F G)) 1 1
      (AdelicGroupPoints.rationalSubgroup F G) levi (fun l => (C.P l).Space) (fun i => (C.Q i).Space))
    (hz : ∀ l x y, P.ρP l ((ordinaryDatum D.hG e).lift x) y = y)
    (m : ℂ) (r : (Σ l, RegularClass (levi l)) → ℂ)
    (hm : IsTraceClass (sliceDisc s L V B₀ P hi (ordinaryDatum.normOneSlice D.hG e) hr
      (fun _ h => h) hz).main ∧ operatorTrace (sliceDisc s L V B₀ P hi
        (ordinaryDatum.normOneSlice D.hG e) hr (fun _ h => h) hz).main = m)
    (hp : ∀ i : Σ l, RegularClass (levi l),
      let T := summandCompression (selectedSpan (s.parts L V (P.ρP i.1) (P.norm_ρP i.1)))
        ((ordinaryDatum.normOneSlice D.hG e).operator hi hr (P.norm_ρP i.1)
          (P.aestronglyMeasurable i.1) (hz i.1) ∘L
          (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)
      IsTraceClass T ∧ operatorTrace T = r i) :
    (∀ p, Operators.Traceable s L V B₀ P (piDisc s L V B₀ P hi p)) ∧
    IntegrableTraces s L V B₀ P hi ∧
    NormalizedDiscrete.coefficient s L V B₀ P hi 0 = m +
      ∑ i : Σ l, RegularClass (levi l), ((levi i.1).coefficient i.2.val : ℂ) * r i := by
  let T := sliceDisc s L V B₀ P hi (ordinaryDatum.normOneSlice D.hG e) hr (fun _ h => h) hz
  have hT (i : Σ l, RegularClass (levi l)) :
      IsTraceClass (T.proper i) ∧ operatorTrace (T.proper i) = r i := hp i
  have h := b.coefficient_zero (B := B₀) (ordinaryDatum.normOneSlice D.hG e) hi hr s L V P
    (fun _ h => h) hz (b.separates_extend D.hG e k) ⟨hm.1, fun i => (hT i).1⟩
  refine ⟨h.1, h.2.1, h.2.2.trans (congrArg₂ (· + ·) hm.2 ?_)⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hT i).2

theorem heightCoefficient_spec (he : (J).Estimated S dn k) :
    (∀ p, Operators.Traceable s L V B₀ P₀ (piDisc s L V B₀ P₀ hi p)) ∧
    IntegrableTraces s L V B₀ P₀ hi ∧
    R.heightCoefficient L V s e b k = (J).trace S dn k := by
  have hk : ∀ᵐ n ∂dn, b.extend D.hG e k n.val = k n :=
    Filter.Eventually.of_forall (b.extend_normOne D.hG e k)
  have h := sum_components (C := C) L V s e b k P₀ (R.full_lift e)
    ((mainTerm D.hG).trace S dn k) (fun i => (R.properTerm i).trace S dn k)
    ⟨R.labelSlice_main_traceClass L V s e hi hr k hk he, R.labelSlice_main_trace L V s e hi hr k hk⟩
    (fun i => ⟨R.labelSlice_proper_traceClass L V s e hi hr k hk he i,
      R.labelSlice_proper_trace L V s e hi hr k hk i⟩)
  exact ⟨h.1, h.2.1, h.2.2.trans (R.trace D.hG S dn k).symm⟩

theorem heightCoefficient_eq_trace (he : (J).Estimated S dn k) :
    R.heightCoefficient L V s e b k = (J).trace S dn k :=
  (R.heightCoefficient_spec L V s e b k he).2.2

end Langlands.TraceFormula.Ordinary.AtZero
