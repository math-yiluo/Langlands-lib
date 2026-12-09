import Langlands.TraceFormula.CyclicInductionSphericalLabelBounds
import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel

/-! # A common family of spherical labels for the cyclic induction fibre -/

noncomputable section

open MeasureTheory IsDedekindDomain NumberField
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

open CyclicInductionFactored

universe u uI uJ

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4600

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] {l m : ℕ} (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L)
  (e₀ : L) (η : HeckeCharacter K) (hη : η.IsUnitary) (S : Finset (Langlands.Global.FinitePlace K))

set_option hygiene false in local notation "TailK" => {p : Langlands.Global.FinitePlace K // p ∉ S}
set_option hygiene false in local notation "TailL" =>
  {w : Langlands.Global.FinitePlace L // w ∉ numberFieldExceptionalPreimage (L := L) S}
set_option hygiene false in local notation "r" => ( (m + 1) * l + m )
set_option hygiene false in local notation "Above" p => FinitePlacesAbove L p
set_option hygiene false in local notation "HK" p => SphericalHeckeAlgebra (CompletionPadic.padicField p) r
set_option hygiene false in local notation "HL" q => SphericalHeckeAlgebra (CompletionPadic.padicField q) m
set_option hygiene false in local notation "E" p => LocalBaseChangeAlgebra K L (.inr p)

private local instance (p : Langlands.Global.FinitePlace K) : Algebra (p.adicCompletion K) (E p) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

set_option hygiene false in local notation "embed[" p "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin (l + 1)) (placeCompletion K (.inr p)) (E p) from
    b.baseChange (placeCompletion K (.inr p))) (m + 1)

set_option maxHeartbeats 4200000 in
/-- The arithmetic upper and lower families carry one bounded, adjoint-compatible
family of Hecke characters. At each good place one matched upper spherical sum
computes the induced character for every upper summand. -/
def CyclicInductionFibreSpectralLabelsStatement : Prop :=
  IsCyclicAlgebra σ (l + 1) →
  (∀ (p : TailK) (q : Above p.1), q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  (∀ p : TailK, HasCyclicInductionSphericalMatchingAt (m := m) p.1 σ b e₀ η hη) →
  ∀ (I : Type uI) (J : Type uJ)
    (P : I → SpectralSystem (Langlands.Global.FinitePlace L) (m + 1))
    (Q : J → SpectralSystem (Langlands.Global.FinitePlace K) (r + 1))
    (hP : ∀ i (q : TailL), q.1 ∉ (P i).exceptional)
    (hQ : ∀ j (p : TailK), p.1 ∉ (Q j).exceptional)
    (χL : I → (q : TailL) → (HL q.1) →ₐ[ℂ] ℂ)
    (χK : J → (p : TailK) → (HK p.1) →ₐ[ℂ] ℂ),
    (∀ i (q : TailL), IsSatakeCharacter (CompletionPadic.padicField q.1) m
      ((P i).eigenvalues q.1 (hP i q)) (χL i q)) →
    (∀ j (p : TailK), IsSatakeCharacter (CompletionPadic.padicField p.1) r
      ((Q j).eigenvalues p.1 (hQ j p)) (χK j p)) →
    (∀ i (q : TailL) h, χL i q (star h) = starRingEnd ℂ (χL i q h)) →
    (∀ j (p : TailK) h, χK j p (star h) = starRingEnd ℂ (χK j p h)) →
    (∀ (q : TailL) (h : HL q.1), ∃ B : ℝ, ∀ i, ‖χL i q h‖ ≤ B) →
    (∀ (p : TailK) (h : HK p.1), ∃ B : ℝ, ∀ j, ‖χK j p h‖ ≤ B) →
    ∃ (s : I ⊕ J → TailK → Eigenvalues (r + 1)) (χ : I ⊕ J → (p : TailK) → (HK p.1) →ₐ[ℂ] ℂ),
      (∀ z (p : TailK), IsSatakeCharacter (CompletionPadic.padicField p.1) r (s z p) (χ z p)) ∧
      (∀ i (p : TailK), (s (.inl i) p).eulerPolynomial =
        (P i).inducedEulerPolynomial p.1 (fun q => hP i (tailPlaceAbove K L p q))) ∧
      (∀ j (p : TailK), (s (.inr j) p).eulerPolynomial = (Q j).eulerPolynomial p.1 (hQ j p)) ∧
      (∀ (p : TailK) (h : HK p.1), ∃ B : ℝ, ∀ z, ‖χ z p h‖ ≤ B) ∧
      (∀ z (p : TailK) (h : HK p.1), χ z p (star h) = starRingEnd ℂ (χ z p h)) ∧
      (∀ j (p : TailK), χ (.inr j) p = χK j p) ∧
      ∀ (p : TailK) (h : HK p.1), ∃ u : (∀ q : Above p.1, HL q.1) →₀ ℂ,
        AreWeightedTransferMatching embed[p.1]
          ((cyclicInductionPlaceCharacter η hη (.inr p.1)).comp GeneralLinear.determinant)
          (cyclicInductionPlaceFactor b η hη σ e₀ (.inr p.1)) (finiteIntegralHaar K (r + 1) p.1)
          (finiteWeilProductHaar K L (m + 1) p.1) (finiteSphericalTest p.1 r h)
          (fun x => u.sum fun α z => z * ∏ q : Above p.1,
            finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q)) ∧
        ∀ i, χ (.inl i) p h = u.sum fun α z => z * ∏ q : Above p.1, χL i (tailPlaceAbove K L p q) (α q)

set_option maxHeartbeats 5200000 in
theorem cyclicInductionFibreSpectralLabels :
    CyclicInductionFibreSpectralLabelsStatement.{u, uI, uJ} (m := m) σ b e₀ η hη S := by
  intro hcyc hRam hMatch I J P Q hP hQ χL χK hSatL hSatK hStarL hStarK hBoundL hBoundK
  have existUpper (p : TailK) :=
    cyclicInductionSphericalLabelBounds.{u, uI} p.1 σ b e₀ η hη hcyc (hRam p) (hMatch p) I P
      (fun i q => hP i (tailPlaceAbove K L p q))
      (fun i q => (P i).eigenvalues q.1 (hP i (tailPlaceAbove K L p q)))
      (fun i q => χL i (tailPlaceAbove K L p q))
      (fun i q => hSatL i (tailPlaceAbove K L p q)) (fun _ _ => rfl)
      (fun i q => hStarL i (tailPlaceAbove K L p q)) (fun q => hBoundL (tailPlaceAbove K L p q))
  choose aL induced hSatI hLabelI hAdjI hBoundI hTests using existUpper
  let s : I ⊕ J → TailK → Eigenvalues (r + 1) :=
    Sum.elim (fun i p => aL p i) (fun j p => (Q j).eigenvalues p.1 (hQ j p))
  let χ (z : I ⊕ J) (p : TailK) : (HK p.1) →ₐ[ℂ] ℂ :=
    z.elim (induced p) (fun j => χK j p)
  refine ⟨s, χ, ?_, fun i p => hLabelI p i, fun _ _ => rfl, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro z p
    cases z with
    | inl i => exact hSatI p i
    | inr j => exact hSatK j p
  · intro p h
    obtain ⟨A, hA⟩ := hBoundI p h
    obtain ⟨B, hB⟩ := hBoundK p h
    refine ⟨max A B, ?_⟩
    intro z
    cases z with
    | inl i => exact (hA i).trans (le_max_left A B)
    | inr j => exact (hB j).trans (le_max_right A B)
  · intro z p h
    cases z with
    | inl i => exact hAdjI p i h
    | inr j => exact hStarK j p h
  · intro p h
    exact hTests p h

end Langlands.TraceFormula
