import Langlands.TraceFormula.MatchedFiniteTestInsertion
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement
import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.BaseChange.SplitPlaceNormalizedAuxiliary

/-! # Concordant test pairs at a split place detected by the grouped upper factor -/

noncomputable section

open MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.Automorphic
open scoped NumberField TensorProduct Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

universe u uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

private local instance splitPairMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance splitPairBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

attribute [local instance] stableComparisonLocalSpaceAddCommGroup

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)
  (σ : L ≃ₐ[K] L) (l : ℕ) (H : CyclicLocalHaarData K L (r + 1)) (p : FinitePlace K)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "Fv" => p.adicCompletion K
set_option hygiene false in
local notation "Ev" => LocalBaseChangeAlgebra K L (.inr p)

private local instance splitPairAlgebra : Algebra Fv Ev :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance splitPairModuleFinite : Module.Finite Fv Ev :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance splitPairModuleTopology : IsModuleTopology Fv Ev :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)
private local instance splitPairUpperT2 : T2Space (GeneralLinear n Ev) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_t2Space_of_finite Fv Ev n
private local instance splitPairUpperLC : LocallyCompactSpace (GeneralLinear n Ev) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_locallyCompactSpace_of_finite Fv Ev n
private local instance splitPairUpperTD : TotallyDisconnectedSpace (GeneralLinear n Ev) := by
  let := FiniteCompletion.valuativeRel p
  let := FiniteCompletion.isNonarchimedeanLocalField p
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n
private local instance splitPairUpperHaar : (finiteWeilProductHaar K L n p).IsHaarMeasure :=
  finiteWeilProductHaar_isHaar K L n p

variable (U : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} U)

set_option hygiene false in
local notation "τ" => tensorPullbackRepresentation n (finiteWeilCoefficient K L p)
  (fun w : FinitePlacesAbove L p => (P.localComponent w.1).representation)
set_option hygiene false in
local notation "αp" => localGalois K L σ (.inr p)

/-- At a finite place `p` of `K` at which `L/K` is cyclic-shift split, a `σ`-stable cusp
with supercuspidal components above `p` has two concordant test pairs for the normalized
finite Haar measures, in the coordinates of `CyclicFiniteTestPair`: one with vanishing
constant terms on both sides, and one (under the twisted elliptic nonvanishing statement)
with regular elliptic and `σ`-elliptic support. On each, the twisted trace of the tensor
product of the components above `p` is nonzero for every admissibility proof and every
`σ`-intertwiner. -/
def SplitPlaceCyclicTestPairsStatement : Prop :=
  SplitTensorTwistedTraceStatement.{u, u} →
  IsCyclicAlgebra σ l →
  IsCyclicShiftSplit K L Fv σ l →
  U.isoClass.IsGaloisStable σ →
  (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsSupercuspidal) →
  H.base (.inr p) = finiteIntegralHaar K n p →
  H.upper (.inr p) = finiteWeilProductHaar K L n p →
  (∃ (q : FinitePlacesAbove L p) (B : CyclicFiniteTestPair K L r σ l H p),
      HasVanishingConstantTerms (B.lower : FiniteLocalGL K n p → ℂ) ∧
      HasVanishingConstantTerms (B.upper q : FiniteLocalGL L n q.1 → ℂ) ∧
      ∀ (hτ : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hτ A.toLinearMap
          (finiteWeilProductTest K L n p B.upper) ≠ 0) ∧
  (TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u} →
    ∃ B : CyclicFiniteTestPair K L r σ l H p,
      IsEllipticSupported (F := Fv) (B.lower : FiniteLocalGL K n p → ℂ) ∧
      IsSigmaEllipticSupported (αp) l
        (finiteWeilProductTest K L n p B.upper : GeneralLinear n Ev → ℂ) ∧
      ∀ (hτ : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hτ A.toLinearMap
          (finiteWeilProductTest K L n p B.upper) ≠ 0)

omit [CompactSpace (AdeleQuotient L)] in
/-- The product test of the transported factors of a split matched array is the grouped
upper test of the array. -/
private theorem finiteWeilProductTest_eq_of_prod
    (ψw : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.1))
    (φ : SchwartzBruhat (GeneralLinear n Ev))
    (hφ : ∀ g, φ g = ∏ w : FinitePlacesAbove L p, ψw w (Matrix.GeneralLinearGroup.map
      (finiteWeilCoefficient K L p w) g)) :
    finiteWeilProductTest K L n p ψw = φ := by
  ext g
  rw [hφ g]
  change (∏ w, ψw w (finiteTensorGLCoordinates K L p n g w)) = _
  simp only [finiteWeilMatrixCoordinates_apply]

/-- Packaging of the cusp-form test pair from its components. -/
private theorem cuspPair_of (q : FinitePlacesAbove L p)
    (f : SchwartzBruhat (FiniteLocalGL K n p))
    (ψw : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.1))
    (hHb : H.base (.inr p) = finiteIntegralHaar K n p)
    (hHu : H.upper (.inr p) = finiteWeilProductHaar K L n p)
    (hc : AreConcordant (αp) l (finiteIntegralHaar K n p) (finiteWeilProductHaar K L n p)
      (finiteWeilProductTest K L n p ψw : GeneralLinear n Ev → ℂ) f)
    (hf : HasVanishingConstantTerms (f : FiniteLocalGL K n p → ℂ))
    (hq : HasVanishingConstantTerms (ψw q : FiniteLocalGL L n q.1 → ℂ))
    (hne : ∀ (hτ : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
      twistedDistribution (finiteWeilProductHaar K L n p) (τ) hτ A.toLinearMap
        (finiteWeilProductTest K L n p ψw) ≠ 0) :
    ∃ (q : FinitePlacesAbove L p) (B : CyclicFiniteTestPair K L r σ l H p),
      HasVanishingConstantTerms (B.lower : FiniteLocalGL K n p → ℂ) ∧
      HasVanishingConstantTerms (B.upper q : FiniteLocalGL L n q.1 → ℂ) ∧
      ∀ (hτ : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hτ A.toLinearMap
          (finiteWeilProductTest K L n p B.upper) ≠ 0 :=
  ⟨q, ⟨f, ψw, by rw [hHb, hHu]; exact hc⟩, hf, hq, hne⟩

/-- Packaging of the elliptic test pair from its components. -/
private theorem ellipticPair_of
    (f : SchwartzBruhat (FiniteLocalGL K n p))
    (ψw : ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.1))
    (hHb : H.base (.inr p) = finiteIntegralHaar K n p)
    (hHu : H.upper (.inr p) = finiteWeilProductHaar K L n p)
    (hc : AreConcordant (αp) l (finiteIntegralHaar K n p) (finiteWeilProductHaar K L n p)
      (finiteWeilProductTest K L n p ψw : GeneralLinear n Ev → ℂ) f)
    (hf : IsEllipticSupported (F := Fv) (f : FiniteLocalGL K n p → ℂ))
    (hs : IsSigmaEllipticSupported (αp) l
      (finiteWeilProductTest K L n p ψw : GeneralLinear n Ev → ℂ))
    (hne : ∀ (hτ : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
      twistedDistribution (finiteWeilProductHaar K L n p) (τ) hτ A.toLinearMap
        (finiteWeilProductTest K L n p ψw) ≠ 0) :
    ∃ B : CyclicFiniteTestPair K L r σ l H p,
      IsEllipticSupported (F := Fv) (B.lower : FiniteLocalGL K n p → ℂ) ∧
      IsSigmaEllipticSupported (αp) l
        (finiteWeilProductTest K L n p B.upper : GeneralLinear n Ev → ℂ) ∧
      ∀ (hτ : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hτ A.toLinearMap
          (finiteWeilProductTest K L n p B.upper) ≠ 0 :=
  ⟨⟨f, ψw, by rw [hHb, hHu]; exact hc⟩, hf, hs, hne⟩

theorem splitPlaceCyclicTestPairs :
    SplitPlaceCyclicTestPairsStatement.{u, uW} K L r σ l H p U P := by
  intro hT hσ hsplit hst hsc hHb hHu
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rw [← hσ.2.1]
    exact Module.finrank_pos.ne')
  have hAux := splitPlaceNormalizedAuxiliary.{u, uW} K L p σ m hsplit r U P hst hsc hT
  have hAux' := @hAux (finiteWeilProductHaar K L n p) (finiteWeilProductHaar_isHaar K L n p) rfl
  refine hAux'.elim fun ι hι => hι.elim fun Θ hΘ => ?_
  have hw := hΘ.2.2 (ι 0) rfl
  have hA := hw.1.1
  have hw' := hw.2.2 hA
  constructor
  · refine hw'.2.2.1.elim fun f hf => hf.elim fun ψ hψ => hψ.elim fun ψw hψw =>
      hψw.elim fun φ h => ?_
    have t1 : finiteWeilProductTest K L n p ψw = φ :=
      finiteWeilProductTest_eq_of_prod K L r p ψw φ h.1.2.2.2.1
    have t3 : ∀ (hG : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hG A.toLinearMap φ ≠ 0 :=
      fun hG A => h.2.2.2.2 hG A
    have t3' : ∀ (hG : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hG A.toLinearMap
          (finiteWeilProductTest K L n p ψw) ≠ 0 :=
      fun hG A h0 => t3 hG A ((congrArg
        (twistedDistribution (finiteWeilProductHaar K L n p) (τ) hG A.toLinearMap) t1).symm.trans
          h0)
    have t4 : AreConcordant (αp) (m + 1) (finiteIntegralHaar K n p)
        (finiteWeilProductHaar K L n p) (φ : GeneralLinear n Ev → ℂ) f :=
      h.1.2.2.2.2.2
    have t4' : AreConcordant (αp) (m + 1) (finiteIntegralHaar K n p)
        (finiteWeilProductHaar K L n p)
        (finiteWeilProductTest K L n p ψw : GeneralLinear n Ev → ℂ) f :=
      (congrArg (fun x : SchwartzBruhat (GeneralLinear n Ev) => AreConcordant (αp) (m + 1)
        (finiteIntegralHaar K n p) (finiteWeilProductHaar K L n p)
        (x : GeneralLinear n Ev → ℂ) f) t1).mpr t4
    have t5 : HasVanishingConstantTerms (f : FiniteLocalGL K n p → ℂ) := h.2.1
    have t6 : HasVanishingConstantTerms (ψw (ι 0) : FiniteLocalGL L n (ι 0).1 → ℂ) :=
      h.2.2.1
    exact cuspPair_of K L r σ (m + 1) H p U P (ι 0) f ψw hHb hHu t4' t5 t6 t3'
  · intro hEll
    refine (hw'.2.2.2 hEll).elim fun f hf => hf.elim fun ψ hψ => hψ.elim fun ψw hψw =>
      hψw.elim fun φ h => ?_
    have t1 : finiteWeilProductTest K L n p ψw = φ :=
      finiteWeilProductTest_eq_of_prod K L r p ψw φ h.1.2.2.2.1
    have t3 : ∀ (hG : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hG A.toLinearMap φ ≠ 0 :=
      fun hG A => h.2.2.2.2 hG A
    have t3' : ∀ (hG : IsAdmissible (τ)) (A : SigmaIntertwiner (αp) n (τ)),
        twistedDistribution (finiteWeilProductHaar K L n p) (τ) hG A.toLinearMap
          (finiteWeilProductTest K L n p ψw) ≠ 0 :=
      fun hG A h0 => t3 hG A ((congrArg
        (twistedDistribution (finiteWeilProductHaar K L n p) (τ) hG A.toLinearMap) t1).symm.trans
          h0)
    have t4 : AreConcordant (αp) (m + 1) (finiteIntegralHaar K n p)
        (finiteWeilProductHaar K L n p) (φ : GeneralLinear n Ev → ℂ) f :=
      h.1.2.2.2.2.2
    have t4' : AreConcordant (αp) (m + 1) (finiteIntegralHaar K n p)
        (finiteWeilProductHaar K L n p)
        (finiteWeilProductTest K L n p ψw : GeneralLinear n Ev → ℂ) f :=
      (congrArg (fun x : SchwartzBruhat (GeneralLinear n Ev) => AreConcordant (αp) (m + 1)
        (finiteIntegralHaar K n p) (finiteWeilProductHaar K L n p)
        (x : GeneralLinear n Ev → ℂ) f) t1).mpr t4
    have t5 : IsEllipticSupported (F := Fv) (f : FiniteLocalGL K n p → ℂ) := h.2.1
    have t6 : IsSigmaEllipticSupported (αp) (m + 1) (φ : GeneralLinear n Ev → ℂ) :=
      h.2.2.1
    have t6' : IsSigmaEllipticSupported (αp) (m + 1)
        (finiteWeilProductTest K L n p ψw : GeneralLinear n Ev → ℂ) :=
      (congrArg (fun x : SchwartzBruhat (GeneralLinear n Ev) => IsSigmaEllipticSupported
        (αp) (m + 1) (x : GeneralLinear n Ev → ℂ)) t1).mpr t6
    exact ellipticPair_of K L r σ (m + 1) H p U P f ψw hHb hHu t4' t5 t6' t3'

end Langlands.TraceFormula
