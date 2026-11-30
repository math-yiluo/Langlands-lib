import Langlands.TraceFormula.BaseChangeFiniteTensorLevels
import Langlands.TraceFormula.AdelicSmoothingTensorSupport

/-! # Smoothing tensors in the actual local matrix coordinates -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Unramified
open Langlands.Hecke.TestFunction

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4200
set_option synthInstance.maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] heckeFieldTopology heckeGeneralLinearTopology

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] [NumberField K] :
    DecidableEq (FinitePlace K) := Classical.decEq _

section Ordinary

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)
  (s : Finset (FinitePlace K)) (v₀ : s) {p : ℕ} [Fact p.Prime] (F : PadicField.{v} p)
  (eF : FiniteCompletion K v₀ ≃+* F.Carrier) (hF : Continuous eF) (hF' : Continuous eF.symm)

local notation "G" => cyclicBaseGroup K (r + 1)
local notation "H" => Langlands.GeneralLinear (r + 1)

/-- The local matrix factors after replacing the ordinary distinguished test. -/
def ordinarySmoothingMatrixFactors
    (infiniteTests : (w : InfinitePlace K) → H (placeCompletion K (.inl w)) → ℂ)
    (fixed : (v : FinitePlace K) → SchwartzBruhat (H (FiniteCompletion K v)))
    (test : SchwartzBruhat (H F.Carrier)) :
    (i : Place K) → H (placeCompletion K i) → ℂ
  | .inl w => infiniteTests w
  | .inr v =>
    Function.update fixed v₀.val (pullback (localFieldGL K r s v₀ F eF hF hF').toHomeomorph test) v

/-- The ordinary smoothing weight has the finite matrix factors of its
finite tensor and the supplied local factors of its archimedean power. -/
theorem ordinarySmoothingMatrixFactors_factorization
    (mInf : Measure (InfiniteAdelicGroupPoints K G)) (a : InfiniteAdelicGroupPoints K G → ℂ)
    (k : ℕ) (infiniteTests : (w : InfinitePlace K) → H (placeCompletion K (.inl w)) → ℂ)
    (hPow : positiveConvolutionPower mInf a k = fun x => ∏ w : InfinitePlace K,
      infiniteTests w (archimedeanTensorCoordinates K G (fun v => localGLHomeomorph K (r + 1) (.inl v)) x w))
    (fixed : (v : FinitePlace K) → SchwartzBruhat (H (FiniteCompletion K v)))
    (test : SchwartzBruhat (H F.Carrier)) :
    let factors := ordinarySmoothingMatrixFactors K r s v₀ F eF hF hF' infiniteTests fixed test
    IsAdelicFactorization K (Finset.univ.disjSum s)
      (fun i x => factors i (localGLEquiv K (r + 1) i x)) (glIntegralFamily K (r + 1))
      (adelicSmoothingWeight K G mInf a
        (placeTensorTest K r s v₀ F eF hF hF' (fun v => fixed v.val) test) k) := by
  intro factors
  apply adelicSmoothingWeight_factorization_of_product K G s (glIntegralFamily K (r + 1))
  · intro x
    rw [hPow]
    apply Finset.prod_congr rfl
    intro w _
    rw [archimedeanTensorCoordinates_apply, ← atInfinitePlace_eq_atPlace_infinite]
    rfl
  · exact placeTensorTest_finite_eq_product K r s v₀ F eF hF hF' fixed test

end Ordinary

section Weil

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
  [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K)) (v₀ : FinitePlace K)

local notation "W" => cyclicWeilGroup K L n
local notation "FW" => FiniteAdelicGroupPoints K W
local notation "H" => Langlands.GeneralLinear n
local notation "B" => fun i : Place K => LocalBaseChangeAlgebra K L i
local notation "U" => fun v : FinitePlace K => localIntegralFamily K L n (Sum.inr v)

/-- The local matrix factors after replacing the upper distinguished test. -/
def weilSmoothingMatrixFactors {E : Type v} [CommRing E] [TopologicalSpace E]
    (eE : B (.inr v₀) ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (infiniteTests : (w : InfinitePlace K) → H (B (.inl w)) → ℂ)
    (fixed : (v : FinitePlace K) → SchwartzBruhat (H (B (.inr v))))
    (test : SchwartzBruhat (H E)) :
    (i : Place K) → H (B i) → ℂ
  | .inl w => infiniteTests w
  | .inr v =>
    Function.update fixed v₀ (pullback (generalLinearRingEquiv eE hE hE').toHomeomorph test) v

/-- The upper smoothing weight has the finite matrix factors of its finite
tensor and the supplied local factors of its archimedean power. -/
theorem weilSmoothingMatrixFactors_factorization {E : Type v} [CommRing E] [TopologicalSpace E]
    (eE : B (.inr v₀) ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hTail : IsClopen (finiteTensorTail K W s U : Set FW))
    (hInt : IsCompact {x : FW | ∀ v, finiteTensorProjection K W v x ∈ U v})
    (mInf : Measure (InfiniteAdelicGroupPoints K W)) (a : InfiniteAdelicGroupPoints K W → ℂ)
    (k : ℕ) (infiniteTests : (w : InfinitePlace K) → H (B (.inl w)) → ℂ)
    (hPow : positiveConvolutionPower mInf a k = fun x => ∏ w : InfinitePlace K,
      infiniteTests w (archimedeanTensorCoordinates K W (fun v => localPointsHomeomorph K L n (.inl v)) x w))
    (fixed : (v : FinitePlace K) → SchwartzBruhat (H (B (.inr v))))
    (test : SchwartzBruhat (H E)) :
    let factors := weilSmoothingMatrixFactors K L n v₀ eE hE hE' infiniteTests fixed test
    IsAdelicFactorization K (Finset.univ.disjSum s)
      (fun i x => factors i (localPointsEquiv K L n i x)) (localIntegralFamily K L n)
      (adelicSmoothingWeight K W mInf a
        (weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed test) k) := by
  intro factors
  apply adelicSmoothingWeight_factorization_of_product K W s (localIntegralFamily K L n)
  · intro x
    rw [hPow]
    apply Finset.prod_congr rfl
    intro w _
    rw [archimedeanTensorCoordinates_apply, ← atInfinitePlace_eq_atPlace_infinite]
    rfl
  · exact weilPlaceTensorTest_finite_eq_product K L n s v₀ eE hE hE' hTail hInt fixed test

/-- The upper smoothing weight of an archimedean function and the finite
tensor `weilPlaceTensorTest` is the restricted tensor of the matrix factors
`weilSmoothingMatrixFactors`, read through `localPointsEquiv`, over all
infinite places and the finite places of `s`, when the archimedean
convolution power is the product of the supplied factors in the local
matrix coordinates. -/
def WeilSmoothingMatrixFactorsStatement : Prop :=
  ∀ {E : Type v} [CommRing E] [TopologicalSpace E]
    (eE : B (.inr v₀) ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm)
    (hTail : IsClopen (finiteTensorTail K W s U : Set FW))
    (hInt : IsCompact {x : FW | ∀ v, finiteTensorProjection K W v x ∈ U v})
    (mInf : Measure (InfiniteAdelicGroupPoints K W)) (a : InfiniteAdelicGroupPoints K W → ℂ)
    (k : ℕ) (infiniteTests : (w : InfinitePlace K) → H (B (.inl w)) → ℂ),
    (positiveConvolutionPower mInf a k = fun x => ∏ w : InfinitePlace K,
      infiniteTests w (archimedeanTensorCoordinates K W
        (fun v => localPointsHomeomorph K L n (.inl v)) x w)) →
    ∀ (fixed : (v : FinitePlace K) → SchwartzBruhat (H (B (.inr v))))
      (test : SchwartzBruhat (H E)),
    let factors := weilSmoothingMatrixFactors K L n v₀ eE hE hE' infiniteTests fixed test
    IsAdelicFactorization K (Finset.univ.disjSum s)
      (fun i x => factors i (localPointsEquiv K L n i x)) (localIntegralFamily K L n)
      (adelicSmoothingWeight K W mInf a
        (weilPlaceTensorTest K L n s v₀ eE hE hE' hTail hInt fixed test) k)

theorem weilSmoothingMatrixFactorsTensor :
    WeilSmoothingMatrixFactorsStatement.{u, v} K L n s v₀ :=
  fun eE hE hE' hTail hInt mInf a k infiniteTests hPow fixed test =>
    weilSmoothingMatrixFactors_factorization K L n s v₀ eE hE hE' hTail hInt mInf a k
      infiniteTests hPow fixed test

end Weil

end Langlands.TraceFormula
