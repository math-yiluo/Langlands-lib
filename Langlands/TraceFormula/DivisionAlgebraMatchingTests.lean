import Langlands.TraceFormula.DivisionAlgebraTraceCharts

/-! # Matching restricted tests with spherical factors -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Hecke

variable {E : Type} [Field E] [NumberField E] {r : ℕ}

local instance matchingTestsGeneralLinearIsAffine (E : Type) [Field E] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of E)

local notation "P" => Langlands.Global.FinitePlace E
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "GLₚ" => fun p : P => PlaceGroupPoints E GLₙ (Sum.inr p)
local notation "Mₚ" => fun p : P => Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)
local notation "Hₚ" => fun p : P => Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r

open scoped Classical

/-- Use the original matrix tests on `Ω` and the prescribed spherical tests outside `Ω`. -/
def withSphericalFactors (Ω : Finset P) (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
    (a : (p : {p : P // p ∉ Ω}) → Hₚ p) (p : P) : SchwartzBruhat (Mₚ p) :=
  if hp : p ∈ Ω then floc p else sphericalMatrixTest (a ⟨p, hp⟩)

theorem withSphericalFactors_of_mem (Ω : Finset P) (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
    (a : (p : {p : P // p ∉ Ω}) → Hₚ p) {p : P} (hp : p ∈ Ω) :
    withSphericalFactors Ω floc a p = floc p :=
  dite_eq_left hp

theorem withSphericalFactors_of_notMem (Ω : Finset P) (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
    (a : (p : {p : P // p ∉ Ω}) → Hₚ p) (p : {p : P // p ∉ Ω}) :
    withSphericalFactors Ω floc a p = sphericalMatrixTest (a p) :=
  dite_eq_right p.2

/-- Read the matrix test at each finite place in the affine points of `GL_{r+1}`. -/
def generalLinearLocalTests (floc : ∀ p : P, SchwartzBruhat (Mₚ p)) (p : P) :
    SchwartzBruhat (GLₚ p) :=
  TestFunction.pullback (localGLHomeomorph E (r + 1) (.inr p)).toHomeomorph (floc p)

theorem generalLinearLocalTests_apply (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
    (p : P) (x : GLₚ p) :
    generalLinearLocalTests floc p x = floc p (localGLEquiv E (r + 1) (.inr p) x) := rfl

/-- The product of the local and archimedean pullbacks on `GL` has the factorization
used in the trace comparison. -/
theorem isAdelicInfiniteFactorization_generalLinear
    (S : Finset P) (fInf : ArchimedeanGL.SmoothCompactKernel E (r + 1))
    (floc : ∀ p : P, SchwartzBruhat (Mₚ p)) :
    IsAdelicInfiniteFactorization E GLₙ S
      (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteEquiv E (r + 1) x))
      (fun p x => floc p (localGLEquiv E (r + 1) (.inr p) x))
      (fun p => glIntegralSubgroup E (r + 1) p)
      (restrictedAdelicTest (integralOpenSubgroup E r) S
        (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1) x))
        (generalLinearLocalTests floc)) := by
  intro x
  rfl

/-- A family with two distinguished factors and a prescribed value at every other index. -/
def withDistinguishedFactors {I : Type*} {B : I → Type*} {i j : I}
    (left : B i) (right : B j) (other : ∀ k, k ≠ i → k ≠ j → B k) (k : I) : B k :=
  if h : k = i then h.symm ▸ left
  else if h' : k = j then h'.symm ▸ right
  else other k h h'

theorem withDistinguishedFactors_left {I : Type*} {B : I → Type*} {i j : I}
    (left : B i) (right : B j) (other : ∀ k, k ≠ i → k ≠ j → B k) :
    withDistinguishedFactors left right other i = left := by
  simp [withDistinguishedFactors]

theorem withDistinguishedFactors_right {I : Type*} {B : I → Type*} {i j : I}
    (left : B i) (right : B j) (other : ∀ k, k ≠ i → k ≠ j → B k) (h : j ≠ i) :
    withDistinguishedFactors left right other j = right := by
  simp [withDistinguishedFactors, h]

theorem withDistinguishedFactors_other {I : Type*} {B : I → Type*} {i j k : I}
    (left : B i) (right : B j) (other : ∀ q, q ≠ i → q ≠ j → B q)
    (hi : k ≠ i) (hj : k ≠ j) :
    withDistinguishedFactors left right other k = other k hi hj := by
  simp [withDistinguishedFactors, hi, hj]

section Division

variable (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
local notation "Dₚ" => fun p : P => PlaceGroupPoints E Gₐ (Sum.inr p)

variable {p₁ p₂ : Langlands.Global.FinitePlace E}

open FiniteAlgebraUnits.PlaceChart

/-- Use the two given tests at the division places, and pull back the matrix test at
each split place. -/
def divisionLocalTests
    (s : ∀ p : P, p ≠ p₁ → p ≠ p₂ →
      FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
    (f₁ : SchwartzBruhat (Dₚ p₁)) (f₂ : SchwartzBruhat (Dₚ p₂))
    (p : P) : SchwartzBruhat (Dₚ p) :=
  withDistinguishedFactors (B := fun q : P => SchwartzBruhat (Dₚ q)) (i := p₁) (j := p₂)
    f₁ f₂
    (fun q h₁ h₂ =>
      Langlands.Hecke.TestFunction.pullback (matrixChart A q r (s q h₁ h₂)).toHomeomorph (floc q))
    p

/-- The product of the division-group local tests and the archimedean pullback has the
factorization used in the trace comparison. -/
theorem isAdelicInfiniteFactorization_division
    (U : ∀ p : P, OpenSubgroup (Dₚ p)) (S : Finset P)
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (fInf : ArchimedeanGL.SmoothCompactKernel E (r + 1))
    (fs : ∀ p : P, SchwartzBruhat (Dₚ p)) :
    IsAdelicInfiniteFactorization E Gₐ S
      (fun x => fInf.1.1
        (Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)))
      (fun p x => fs p x) (fun p => (U p).toSubgroup)
      (restrictedAdelicTest U S (fun x => fInf.1.1 (finiteAlgebraInfiniteChart A sInf x)) fs) := by
  intro x
  rfl

end Division

end Langlands.TraceFormula
