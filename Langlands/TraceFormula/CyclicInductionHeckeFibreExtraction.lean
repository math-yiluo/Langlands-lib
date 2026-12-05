import Langlands.BaseChange.UnramifiedHecke
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.Representation.Unramified.WeakTransfer
import Langlands.TraceFormula.SeparatedFactoredTraceComparison

/-! # Restricting cyclic induction trace expansions to an upper Hecke fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField

universe uK uL uI uJ uX

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private theorem satakeCharacter_eq_iff_eulerPolynomial_eq {p : ℕ} [Fact p.Prime]
    {F : PadicField.{uK} p} {n : ℕ} {s t : Eigenvalues (n + 1)}
    {χ ξ : SphericalHeckeAlgebra F n →ₐ[ℂ] ℂ}
    (hχ : IsSatakeCharacter F n s χ) (hξ : IsSatakeCharacter F n t ξ) :
    χ = ξ ↔ s.eulerPolynomial = t.eulerPolynomial := by
  constructor
  · intro h
    apply congrArg Eigenvalues.eulerPolynomial
    apply eq_of_standardHeckeScalar_eq F
    intro i
    rw [← hχ i, h, hξ i]
  · intro h
    cases Eigenvalues.eulerPolynomial_injective h
    exact hχ.unique hξ

set_option maxHeartbeats 800000 in
/-- In a comparison of factored trace expansions, restrict both sums to the Hecke
character of a chosen upper term. The supplied Satake spectra identify the upper
fibre by induced Euler polynomials and the lower fibre consists of arithmetic weak
inductions. The common trace sum uses the same restricted families for every test. -/
def CyclicInductionHeckeFibreExtractionStatement : Prop :=
  ∀ (K : Type uK) (L : Type uL) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (n r : ℕ), n + 1 = (r + 1) * Module.finrank K L →
  ∀ (S : Finset (FinitePlace K)) (I : Type uI) (J : Type uJ) (X : Type uX)
    (P : I → SpectralSystem (FinitePlace L) (r + 1))
    (D : J → SpectralSystem (FinitePlace K) (n + 1)),
    let V := {p : FinitePlace K // p ∉ S}
    let H := fun p : V => SphericalHeckeAlgebra (CompletionPadic.padicField p.1) n
    letI : ∀ p : V, Semiring (H p) := fun _ => inferInstance
    letI : ∀ p : V, Algebra ℂ (H p) := fun _ => inferInstance
    ∀ (χ : I ⊕ J → (p : V) → H p →ₐ[ℂ] ℂ)
      (s : I ⊕ J → V → Eigenvalues (n + 1))
      (a : I → ℂ) (b : J → ℂ) (ordinary : I → X → ℂ) (twisted : J → X → ℂ) (c : ℂ),
    (∀ z (p : V), IsSatakeCharacter (CompletionPadic.padicField p.1) n (s z p) (χ z p)) →
    (∀ i (p : V), ∃ h : ∀ w : FinitePlacesAbove L p.1, w.1 ∉ (P i).exceptional,
      (s (.inl i) p).eulerPolynomial = (P i).inducedEulerPolynomial p.1 h) →
    (∀ j (p : V), ∃ h : p.1 ∉ (D j).exceptional,
      (s (.inr j) p).eulerPolynomial = (D j).eulerPolynomial p.1 h) →
    (∀ (p : V) (h : H p), ∃ C : ℝ, ∀ z, ‖χ z p h‖ ≤ C) →
    (∀ (p : V) (h : H p), ∃ h' : H p, ∀ z, χ z p h' = starRingEnd ℂ (χ z p h)) →
    (∀ (x : X) (T : Finset V) (h : (p : V) → H p), ∃ A B : ℂ,
      HasSum (fun i => (a i * ordinary i x) * ∏ p ∈ T, χ (.inl i) p (h p)) A ∧
      HasSum (fun j => (b j * twisted j x) * ∏ p ∈ T, χ (.inr j) p (h p)) B ∧ A = c * B) →
    ∀ i₀ : I,
    let I₀ := HeckeCharacterFiber (fun i : I => χ (.inl i)) (χ (.inl i₀))
    let J₀ := HeckeCharacterFiber (fun j : J => χ (.inr j)) (χ (.inl i₀))
    (∀ i : I, (∀ p : V, χ (.inl i) p = χ (.inl i₀) p) ↔
      ∀ p : V,
        ∃ (h₀ : ∀ w : FinitePlacesAbove L p.1, w.1 ∉ (P i₀).exceptional)
          (h : ∀ w : FinitePlacesAbove L p.1, w.1 ∉ (P i).exceptional),
          (P i₀).inducedEulerPolynomial p.1 h₀ = (P i).inducedEulerPolynomial p.1 h) ∧
    (∀ i : I₀, ∀ᶠ p : FinitePlace K in Filter.cofinite,
      ∃ (h₀ : ∀ w : FinitePlacesAbove L p, w.1 ∉ (P i₀).exceptional)
        (h : ∀ w : FinitePlacesAbove L p, w.1 ∉ (P i.1).exceptional),
        (P i₀).inducedEulerPolynomial p h₀ = (P i.1).inducedEulerPolynomial p h) ∧
    (∀ j : J₀, (D j.1).IsArithmeticWeakInductionOf (P i₀)) ∧
    ∀ x : X, ∃ z : ℂ,
      HasSum (fun i : I₀ => a i.1 * ordinary i.1 x) z ∧
      HasSum (fun j : J₀ => (c * b j.1) * twisted j.1 x) z

set_option maxHeartbeats 800000 in
theorem cyclicInductionHeckeFibreExtraction :
    CyclicInductionHeckeFibreExtractionStatement.{uK, uL, uI, uJ, uX} := by
  classical
  intro K L _ _ _ _ _ n r hn S I J X P D V H χ s a b ordinary twisted c
    hSatake hP hD hBound hStar hCompare i₀ I₀ J₀
  have hlabel (z : I ⊕ J) (p : V) :
      χ z p = χ (.inl i₀) p ↔
        (s z p).eulerPolynomial = (s (.inl i₀) p).eulerPolynomial :=
    satakeCharacter_eq_iff_eulerPolynomial_eq (hSatake z p) (hSatake (.inl i₀) p)
  have hleft (i : I) : (∀ p : V, χ (.inl i) p = χ (.inl i₀) p) ↔
      ∀ p : V,
        ∃ (h₀ : ∀ w : FinitePlacesAbove L p.1, w.1 ∉ (P i₀).exceptional)
          (h : ∀ w : FinitePlacesAbove L p.1, w.1 ∉ (P i).exceptional),
          (P i₀).inducedEulerPolynomial p.1 h₀ = (P i).inducedEulerPolynomial p.1 h := by
    constructor
    · intro heq p
      obtain ⟨h₀, hP₀⟩ := hP i₀ p
      obtain ⟨h, hPi⟩ := hP i p
      exact ⟨h₀, h, hP₀.symm.trans (((hlabel (.inl i) p).mp (heq p)).symm.trans hPi)⟩
    · intro heq p
      obtain ⟨_, _, hp⟩ := heq p
      obtain ⟨_, hP₀⟩ := hP i₀ p
      obtain ⟨_, hPi⟩ := hP i p
      exact (hlabel (.inl i) p).mpr (hPi.trans (hp.symm.trans hP₀.symm))
  refine ⟨hleft, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [S.eventually_cofinite_notMem] with p hp
    exact (hleft i.1).mp i.2 ⟨p, hp⟩
  · intro j
    refine ⟨hn, ?_⟩
    filter_upwards [S.eventually_cofinite_notMem, eventually_ramificationIdx_eq_one K L]
      with p hp hram
    let v : V := ⟨p, hp⟩
    obtain ⟨h₀, hP₀⟩ := hP i₀ v
    obtain ⟨h, hDj⟩ := hD j.1 v
    exact ⟨h, h₀, fun w => hram w.1 w.2,
      hDj.symm.trans (((hlabel (.inr j.1) v).mp (j.2 v)).trans hP₀)⟩
  · intro x
    have heq := @boundedCharacterTraceComparison I J V H
      (fun _ => inferInstance) (fun _ => inferInstance) χ
      (fun i => a i * ordinary i x) (fun j => b j * twisted j x)
      c hBound hStar (hCompare x) i₀
    change (∑' i : I₀, a i.1 * ordinary i.1 x) = c * ∑' j : J₀, b j.1 * twisted j.1 x at heq
    obtain ⟨A, B, hA, hB, _⟩ := hCompare x ∅ fun _ => 1
    simp only [Finset.prod_empty, mul_one] at hA hB
    have hupper : Summable (fun i : I₀ => a i.1 * ordinary i.1 x) := hA.summable.subtype _
    have hlower : Summable (fun j : J₀ => b j.1 * twisted j.1 x) := hB.summable.subtype _
    have hscaled := hlower.hasSum.mul_left c
    rw [← heq] at hscaled
    exact ⟨_, hupper.hasSum, by simpa only [mul_assoc] using hscaled⟩

end Langlands.TraceFormula
