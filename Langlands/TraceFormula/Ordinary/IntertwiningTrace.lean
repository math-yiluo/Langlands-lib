import Langlands.TraceFormula.Ordinary.RelativeIntegral
import Langlands.TraceFormula.Ordinary.SplitExpansion

/-! # From an intertwining operator decomposition to split integrals -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.Ordinary

universe u v w

namespace WeightedOperators

variable {V : Type u} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{v} V)

/-- Pair a variable intertwining operator with a fixed trace-class action. -/
def pairing (f : V) : (T.space →L[ℂ] T.space) →ₗ[ℂ] ℂ where
  toFun A := operatorTrace (A ∘L T.action f)
  map_add' A B := by
    change operatorTrace ((A + B) ∘L T.action f) = _
    rw [ContinuousLinearMap.add_comp]
    exact operatorTrace_add _ _ (isTraceClass_postcomp _ _ (T.traceClass f))
      (isTraceClass_postcomp _ _ (T.traceClass f))
  map_smul' c A := by
    change operatorTrace ((c • A) ∘L T.action f) = _
    rw [ContinuousLinearMap.smul_comp, RingHom.id_apply]
    exact operatorTrace_smul _ _ (isTraceClass_postcomp _ _ (T.traceClass f))

theorem norm_pairing_le (f : V) (A : T.space →L[ℂ] T.space) {c : ℝ}
    (hc : HasTracePairingBound (T.action f) c) : ‖T.pairing f A‖ ≤ ‖A‖ * c := hc.2.2 A

theorem trace_eq_pairing (f : V) : T.trace f = T.pairing f T.weight := rfl

theorem trace_zero_of_action (f : V) (hz : T.action f = 0) : T.trace f = 0 := by
  rw [trace_apply, hz, ContinuousLinearMap.comp_zero, operatorTrace_zero]

end WeightedOperators

namespace LeviInputs.Level

open LeviSystem

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} (C : GlobalLabels.{w} P t) {M N : S.Levi}

/-- A common induced space for each global representation and frequency.
Only spherical classes need the local operators for intermediate Levis. -/
structure IntertwiningData (h : M ≤ N) where
  induced : (C.component M).support t → L.RelativeTwists h → WeightedOperators.{v} (L.Tests N)
  localWeight : ∀ {K : S.Levi}, M ≤ K → K ≤ N → ∀ σ : C.Spherical M,
    ∀ η : L.RelativeTwists h, (induced σ.val η).space →L[ℂ] (induced σ.val η).space

namespace IntertwiningData

variable {C} {h : M ≤ N} (A : IntertwiningData.{v,w} C h) (D : OutsideData C)
  (W : L.CharacterData.{0,v}) (f : L.Tests N) {K : S.Levi}

/-- The summand in (3.14), including the discrete coefficient. -/
def globalTerm (σ : (C.component M).support t) (η : L.RelativeTwists h) : ℂ :=
  (C.component M).data.aDisc σ.val * (A.induced σ η).trace f

/-- The local normalized trace on the full relative axis. -/
def localTrace (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h) : ℂ :=
  (A.induced σ.val η).pairing f (A.localWeight i k σ η)

/-- Extend by zero off the Levi interval. -/
def piece (σ : C.Spherical M) (η : L.RelativeTwists h) (K : S.Levi) :
    (A.induced σ.val η).space →L[ℂ] (A.induced σ.val η).space :=
  if i : M ≤ K then if k : K ≤ N then
    D.ratio M K σ (D.parameter i (L.restrictTwist i k η)) • A.localWeight i k σ η
  else 0 else 0

def pieceTerm (σ : C.Spherical M) (K : S.Levi) (η : L.RelativeTwists h) : ℂ :=
  if i : M ≤ K then if k : K ≤ N then D.fullTerm i k σ (A.localTrace f i k σ) η
  else 0 else 0

theorem trace_split (σ : C.Spherical M) (η : L.RelativeTwists h)
    (hs : (A.induced σ.val η).weight = ∑ K, A.piece D σ η K) :
    A.globalTerm f σ.val η = ∑ K, A.pieceTerm D f σ K η := by
  rw [globalTerm, WeightedOperators.trace_eq_pairing, hs, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases i : M ≤ K <;> by_cases k : K ≤ N <;>
    simp [piece, pieceTerm, i, k, OutsideData.fullTerm, OutsideData.term, localTrace, mul_assoc]

theorem ramified_zero (σ : (C.component M).support t)
    (hz : ∀ᵐ η ∂P.axis h, (A.induced σ η).action f = 0) :
    (∫ η, A.globalTerm f σ η ∂P.axis h) = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with η hη
  rw [globalTerm, WeightedOperators.trace_zero_of_action _ _ hη, mul_zero, Pi.zero_apply]

variable (H : D.HeightPairing) (hn : D.NormalizedAxes)
  (hi : ∀ (K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    Integrable (D.fullTerm i k σ (A.localTrace f i k σ)) (P.axis h))
  (hc : ∀ (K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    ∀ᵐ ξ ∂P.axis i, (∫ ψ, A.localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
      W.weighted N K k (P.branch i (C.inside M σ) ξ) f)

include hi in
theorem integrable_piece (σ : C.Spherical M) (K : S.Levi) :
    Integrable (A.pieceTerm D f σ K) (P.axis h) := by
  unfold pieceTerm
  by_cases i : M ≤ K
  · by_cases k : K ≤ N
    · simpa only [dite_eq_left i, dite_eq_left k] using hi K i k σ
    · simp only [dite_eq_left i, dite_eq_right k]
      exact integrable_zero _ _ _
  · simp only [dite_eq_right i]
    exact integrable_zero _ _ _

include H hn hi hc in
theorem integral_piece (σ : C.Spherical M) (K : S.Levi) :
    (∫ η, A.pieceTerm D f σ K η ∂P.axis h) = D.splitTerm W N M f K σ := by
  by_cases i : M ≤ K
  · by_cases k : K ≤ N
    · simp only [pieceTerm, OutsideData.splitTerm, dite_eq_left i, dite_eq_left k]
      rw [OutsideData.integral_fullTerm H i k σ _ hn (hi K i k σ)]
      apply integral_congr_ae
      filter_upwards [hc K i k σ] with ξ hξ
      rw [hξ]
    · simp [pieceTerm, OutsideData.splitTerm, k]
  · simp [pieceTerm, OutsideData.splitTerm, i]

include H hn hi hc in
theorem integral_globalTerm (σ : C.Spherical M)
    (hs : ∀ᵐ η ∂P.axis h, (A.induced σ.val η).weight = ∑ K, A.piece D σ η K) :
    (∫ η, A.globalTerm f σ.val η ∂P.axis h) = ∑ K, D.splitTerm W N M f K σ := by
  have he : A.globalTerm f σ.val =ᵐ[P.axis h] fun η => ∑ K, A.pieceTerm D f σ K η :=
    hs.mono fun η hη => A.trace_split D f σ η hη
  rw [integral_congr_ae he, integral_finsetSum _ (fun K _ => A.integrable_piece D f hi σ K)]
  exact Finset.sum_congr rfl fun K _ => A.integral_piece D W f H hn hi hc σ K

include H hn hi hc in
theorem integral_sum (hr : ∀ σ : (C.component M).support t, ¬ (C.level M).Unramified σ.val →
      ∀ᵐ η ∂P.axis h, (A.induced σ η).action f = 0)
    (hs : ∀ σ : C.Spherical M,
      ∀ᵐ η ∂P.axis h, (A.induced σ.val η).weight = ∑ K, A.piece D σ η K) :
    (∑' σ, ∫ η, A.globalTerm f σ η ∂P.axis h) =
      ∑' σ : C.Spherical M, ∑ K, D.splitTerm W N M f K σ := by
  rw [← tsum_subtype_eq_of_support_subset (f := fun σ => ∫ η, A.globalTerm f σ η ∂P.axis h)
    (s := {σ : (C.component M).support t | (C.level M).Unramified σ.val}) (by
      intro σ hσ
      by_contra hz
      exact hσ (A.ramified_zero f σ (hr σ hz)))]
  exact tsum_congr fun σ => A.integral_globalTerm D W f H hn hi hc σ (hs σ)

end IntertwiningData
end LeviInputs.Level
end Langlands.TraceFormula.Ordinary
