import Langlands.TraceFormula.UniformMatchedSmoothingAcrossLevels
import Langlands.TraceFormula.RegularMatchedFiniteTensor

/-! # Insertion of concordant pure finite tests at new base places -/

noncomputable section

open MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.TraceFormula.GlobalizationTensor
open scoped NumberField Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000

private local instance finiteInsertionMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance finiteInsertionBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)
  (σ : L ≃ₐ[K] L) (l : ℕ) (H : CyclicLocalHaarData K L (r + 1))

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "SU[" s "]" => numberFieldExceptionalPreimage (L := L) s

/-- One concordant pair at a finite base place, whose upper test is a tensor
in the actual completion coordinates. -/
@[ext]
structure CyclicFiniteTestPair (p : FinitePlace K) where
  lower : SchwartzBruhat (FiniteLocalGL K n p)
  upper : ∀ q : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n q.1)
  matching : AreConcordant (localGalois K L σ (.inr p)) l
    (H.base (.inr p)) (H.upper (.inr p)) (finiteWeilProductTest K L n p upper) lower

variable {K L r σ l H} {s t : Finset (FinitePlace K)}
  (P : CyclicMatchedFiniteTests K L r σ l H s)

/-- The actual local pair at a place already belonging to the given level. -/
def CyclicMatchedFiniteTests.localPair (p : s) :
    CyclicFiniteTestPair K L r σ l H p.1 where
  lower := P.lower p
  upper q := P.upper (finitePreimagePlace K L s p q)
  matching := P.matching p

/-- Assemble chosen local pairs in the adelic tensor family, with the indicated
elliptic place and auxiliary cusp-form place. -/
theorem exists_matchedFiniteTests_of_localPairs
    (B : (p : s) → CyclicFiniteTestPair K L r σ l H p.1)
    (v aux : s) (q : FinitePlacesAbove L aux.1)
    (hvF : IsEllipticSupported (F := v.1.adicCompletion K) (B v).lower)
    (hvE : IsSigmaEllipticSupported (localGalois K L σ (.inr v.1)) l
      (finiteWeilProductTest K L n v.1 (B v).upper))
    (hauxF : HasVanishingConstantTerms ((B aux).lower : FiniteLocalGL K n aux.1 → ℂ))
    (hauxE : HasVanishingConstantTerms ((B aux).upper q : FiniteLocalGL L n q.1 → ℂ)) :
    ∃ Q : CyclicMatchedFiniteTests K L r σ l H s,
      Q.ellipticPlace = v ∧ Q.lowerCuspidalPlace = aux ∧
      Q.upperCuspidalPlace = finitePreimagePlace K L s aux q ∧ ∀ p, Q.localPair p = B p := by
  let φ := upperFiniteTestFamily K L n s fun p => (B p).upper
  have hg (p : s) : finiteWeilLocalTensorTest K L n s φ p =
      finiteWeilProductTest K L n p.1 (B p).upper :=
    finiteWeilLocalTensorTest_upperFiniteTestFamily K L n s (fun p => (B p).upper) p
  let Q : CyclicMatchedFiniteTests K L r σ l H s :=
    ⟨v, aux, finitePreimagePlace K L s aux q, fun p => (B p).lower, φ,
      fun p => by rw [hg p]; exact (B p).matching, hauxF,
      by simpa only [φ, upperFiniteTestFamily_apply] using hauxE, hvF,
      by rw [hg v]; exact hvE⟩
  refine ⟨Q, rfl, rfl, rfl, fun p => CyclicFiniteTestPair.ext rfl ?_⟩
  funext w
  exact upperFiniteTestFamily_apply K L n s (fun p => (B p).upper) p w

/-- New matched finite pairs can be inserted with the old pairs and all the
specified cusp-form and elliptic places retained exactly. -/
def MatchedFiniteTestInsertionStatement : Prop :=
  s ⊆ t →
  ∀ U : (p : {v : t // v.1 ∉ s}) → CyclicFiniteTestPair K L r σ l H p.1.1,
    ∃ Q : CyclicMatchedFiniteTests K L r σ l H t,
      Q.ellipticPlace.1 = P.ellipticPlace.1 ∧
      Q.lowerCuspidalPlace.1 = P.lowerCuspidalPlace.1 ∧
      Q.upperCuspidalPlace.1 = P.upperCuspidalPlace.1 ∧
      (∀ (p : t) (hp : p.1 ∈ s), Q.localPair p = P.localPair ⟨p.1, hp⟩) ∧
      ∀ (p : t) (hp : p.1 ∉ s), Q.localPair p = U ⟨p, hp⟩

theorem matchedFiniteTestInsertion : MatchedFiniteTestInsertionStatement (t := t) P := by
  classical
  intro hst U
  let ep : t := ⟨P.ellipticPlace.1, hst P.ellipticPlace.2⟩
  let cp : t := ⟨P.lowerCuspidalPlace.1, hst P.lowerCuspidalPlace.2⟩
  let cq : SU[t] := ⟨P.upperCuspidalPlace.1,
    numberFieldExceptionalPreimage_mono K L hst P.upperCuspidalPlace.2⟩
  let B (p : t) : CyclicFiniteTestPair K L r σ l H p.1 :=
    if hp : p.1 ∈ s then P.localPair ⟨p.1, hp⟩ else U ⟨p, hp⟩
  have hB (p : t) (hp : p.1 ∈ s) : B p = P.localPair ⟨p.1, hp⟩ := dite_eq_left hp
  let f (p : t) := (B p).lower
  let a (p : t) := (B p).upper
  let φ := upperFiniteTestFamily K L n t a
  have hgroup (p : t) : finiteWeilLocalTensorTest K L n t φ p =
      finiteWeilProductTest K L n p.1 (B p).upper :=
    finiteWeilLocalTensorTest_upperFiniteTestFamily K L n t a p
  have hupperCusp : HasVanishingConstantTerms (φ cq : FiniteLocalGL L n cq.1 → ℂ) := by
    let p : t := ⟨cq.1.under (NumberField.RingOfIntegers K),
      (mem_numberFieldExceptionalPreimage t cq.1).mp cq.2⟩
    let q : FinitePlacesAbove L p.1 := ⟨cq.1, inferInstance⟩
    have hp : p.1 ∈ s :=
      (mem_numberFieldExceptionalPreimage s P.upperCuspidalPlace.1).mp P.upperCuspidalPlace.2
    change HasVanishingConstantTerms ((B p).upper q : FiniteLocalGL L n cq.1 → ℂ)
    rw [hB p hp]
    exact P.upper_cuspidal
  let Q : CyclicMatchedFiniteTests K L r σ l H t :=
    { ellipticPlace := ep
      lowerCuspidalPlace := cp
      upperCuspidalPlace := cq
      lower := f
      upper := φ
      matching := fun p => by
        rw [hgroup p]
        exact (B p).matching
      lower_cuspidal := by
        change HasVanishingConstantTerms ((B cp).lower : FiniteLocalGL K n cp.1 → ℂ)
        rw [hB cp P.lowerCuspidalPlace.2]
        exact P.lower_cuspidal
      upper_cuspidal := hupperCusp
      lower_elliptic := by
        change IsEllipticSupported ((B ep).lower : _ → ℂ)
        rw [hB ep P.ellipticPlace.2]
        exact P.lower_elliptic
      upper_elliptic := by
        rw [hgroup ep, hB ep P.ellipticPlace.2]
        exact P.upper_elliptic }
  have hQ (p : t) : Q.localPair p = B p := by
    refine CyclicFiniteTestPair.ext rfl ?_
    funext q
    exact upperFiniteTestFamily_apply K L n t a p q
  refine ⟨Q, rfl, rfl, rfl, ?_, ?_⟩
  · exact fun p hp => (hQ p).trans (hB p hp)
  · exact fun p hp => (hQ p).trans (dite_eq_right hp)

end Langlands.TraceFormula
