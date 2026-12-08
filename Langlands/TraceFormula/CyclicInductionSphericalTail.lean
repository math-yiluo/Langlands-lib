import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel
import Langlands.TraceFormula.CyclicInductionSphericalLabelBounds

/-! # Spherical characters and test matching outside a finite level -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open CyclicInductionFactored

universe u uI uJ

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] {l m : ℕ}

set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "Fᵥ" p => p.1.adicCompletion K
set_option hygiene false in
local notation "Eᵥ" p => LocalBaseChangeAlgebra K L (.inr p.1)

private local instance (v : Langlands.Global.FinitePlace K) :
    Algebra (v.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr v)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

omit [FiniteDimensional K L] in
/-- In a common universe, the lifted level is the finite exceptional preimage. -/
theorem cyclicInductionUpperLevel_eq_exceptionalPreimage (s : Finset (Langlands.Global.FinitePlace K)) :
    cyclicInductionUpperLevel (E := L) s = numberFieldExceptionalPreimage (L := L) s := by
  ext w
  rw [cyclicInductionUpperLevel, FunctionalEquationComparison.mem_finitePlacesOver,
    mem_numberFieldExceptionalPreimage]

variable (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (s : Finset (Langlands.Global.FinitePlace K))

set_option hygiene false in local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in local notation "V" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in local notation "W" => {q : Langlands.Global.FinitePlace L // q ∉ SU}
set_option hygiene false in
local notation "H[" p "]" => SphericalHeckeAlgebra (CompletionPadic.padicField p.1) r
set_option hygiene false in
local notation "Hᵤ[" q "]" => SphericalHeckeAlgebra (CompletionPadic.padicField q) m
set_option hygiene false in
local notation "A[" p "]" => (∀ q : FinitePlacesAbove L p.1, Hᵤ[q.1])

set_option maxHeartbeats 4200000 in
/-- The two spherical families have characters on the base Hecke algebras outside the
level. The upper labels are induced along the fibres and their character evaluations
are given by finite sums of matching upper spherical tensors. -/
def CyclicInductionSphericalTailStatement : Prop :=
  IsCyclicAlgebra σ (l + 1) →
  (∀ (p : V) (q : FinitePlacesAbove L p.1), q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  (∀ p : V, HasCyclicInductionSphericalMatchingAt (m := m) p.1 σ b e₀ χ hχ) →
  ∀ (I : Type uI) (J : Type uJ) (t : I → W → Eigenvalues (m + 1)) (d : J → V → Eigenvalues (r + 1))
    (η : I → (q : W) → Hᵤ[q.1] →ₐ[ℂ] ℂ) (ξ : J → (p : V) → H[p] →ₐ[ℂ] ℂ),
    (∀ (i : I) (q : W), IsSatakeCharacter (CompletionPadic.padicField q.1) m (t i q) (η i q)) →
    (∀ (j : J) (p : V), IsSatakeCharacter (CompletionPadic.padicField p.1) r (d j p) (ξ j p)) →
    (∀ (i : I) (q : W) (h : Hᵤ[q.1]), η i q (star h) = starRingEnd ℂ (η i q h)) →
    (∀ (j : J) (p : V) (h : H[p]), ξ j p (star h) = starRingEnd ℂ (ξ j p h)) →
    (∀ (q : W) (h : Hᵤ[q.1]), ∃ C : ℝ, ∀ i, ‖η i q h‖ ≤ C) →
    (∀ (p : V) (h : H[p]), ∃ C : ℝ, ∀ j, ‖ξ j p h‖ ≤ C) →
    let S := fun i => SpectralSystem.mk SU fun q hq => t i ⟨q, hq⟩
    let D := fun j => SpectralSystem.mk s fun p hp => d j ⟨p, hp⟩
    ∃ (a : I ⊕ J → V → Eigenvalues (r + 1))
      (ω : (I ⊕ J) → (p : V) → H[p] →ₐ[ℂ] ℂ)
      (u : ∀ p : V, H[p] → A[p] →₀ ℂ),
      (∀ (z : I ⊕ J) (p : V), IsSatakeCharacter (CompletionPadic.padicField p.1) r (a z p) (ω z p)) ∧
      (∀ i (p : V), ∃ hp : ∀ q : FinitePlacesAbove L p.1, q.1 ∉ (S i).exceptional,
        (a (.inl i) p).eulerPolynomial = (S i).inducedEulerPolynomial p.1 hp) ∧
      (∀ j (p : V), ∃ hp : p.1 ∉ (D j).exceptional,
        (a (.inr j) p).eulerPolynomial = (D j).eulerPolynomial p.1 hp) ∧
      (∀ (p : V) (h : H[p]), ∃ C : ℝ, ∀ z, ‖ω z p h‖ ≤ C) ∧
      (∀ (p : V) (h : H[p]), ∃ h' : H[p], ∀ z, ω z p h' = starRingEnd ℂ (ω z p h)) ∧
      (∀ (j : J) (p : V), ω (.inr j) p = ξ j p) ∧
      (∀ (p : V) (h : H[p]), AreWeightedTransferMatching (algebraRestrictionEmbedding
          (show Module.Basis (Fin (l + 1)) (Fᵥ p) (Eᵥ p) from b.baseChange (Fᵥ p)) (m + 1))
        ((cyclicInductionPlaceCharacter χ hχ (.inr p.1)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr p.1)) (finiteIntegralHaar K (r + 1) p.1)
        (finiteWeilProductHaar K L (m + 1) p.1) (finiteSphericalTest p.1 r h)
        (fun x => (u p h).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))) ∧
      ∀ (p : V) (h : H[p]) i, ω (.inl i) p h =
        (u p h).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          η i (tailPlaceAbove K L p q) (α q)

set_option maxHeartbeats 6200000 in
theorem cyclicInductionSphericalTail :
    CyclicInductionSphericalTailStatement.{u, uI, uJ} (m := m) σ b e₀ χ hχ s := by
  classical
  intro hcyc hRam hMatch I J t d η ξ hη hξ hsη hsξ hbη hbξ
  let S := fun i => SpectralSystem.mk SU fun q hq => t i ⟨q, hq⟩
  have hData (p : V) := cyclicInductionSphericalLabelBounds p.1 σ b e₀ χ hχ
    hcyc (hRam p) (hMatch p) I S
    (fun _ q => (tailPlaceAbove K L p q).2)
    (fun i q => t i (tailPlaceAbove K L p q))
    (fun i q => η i (tailPlaceAbove K L p q))
    (fun i q => hη i (tailPlaceAbove K L p q)) (fun _ _ => rfl)
    (fun i q => hsη i (tailPlaceAbove K L p q)) (fun q => hbη (tailPlaceAbove K L p q))
  choose a ω hSat hEuler hStar hBound hTests using hData
  choose u hOrb hVal using hTests
  refine ⟨Sum.elim (fun i p => a p i) d, Sum.elim (fun i p => ω p i) ξ, u,
    ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, hOrb, hVal⟩
  · intro z p
    cases z with
    | inl i => exact hSat p i
    | inr j => exact hξ j p
  · exact fun i p => ⟨fun q => (tailPlaceAbove K L p q).2, hEuler p i⟩
  · exact fun _ p => ⟨p.2, rfl⟩
  · intro p h
    obtain ⟨C, hC⟩ := hBound p h
    obtain ⟨D, hD⟩ := hbξ p h
    refine ⟨max C D, fun z => ?_⟩
    cases z with
    | inl i => exact (hC i).trans (le_max_left _ _)
    | inr j => exact (hD j).trans (le_max_right _ _)
  · intro p h
    refine ⟨star h, fun z => ?_⟩
    cases z with
    | inl i => exact hStar p i h
    | inr j => exact hsξ j p h

end Langlands.TraceFormula
