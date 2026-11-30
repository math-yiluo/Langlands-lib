import Langlands.TraceFormula.AdelicHaarNormalization
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingStatement
import Langlands.TraceFormula.GeneralLinearIntegralFamilyTopologyStatement

/-! # Local and complementary Haar measures for cyclic base change of `GL_n` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (S : Finset (Place K))
  (hS : ∀ w : InfinitePlace K, (Sum.inl w : Place K) ∈ S)
  (htop : GeneralLinearIntegralFamilyTopologyStatement.{u})

section Weil

variable (mE : ∀ i : Place K, Measure (GeneralLinear n (LocalBaseChangeAlgebra K L i)))
  (hE : ∀ i ∈ S, (mE i).IsHaarMeasure)

/-- Haar data on the local factors of `Res_{L/K} GL_n`, extending the measures at `S`. -/
def weilHaarFactors : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S :=
  AdelicHaarFactors.ofLocalMeasures K Wₙ _ S
    (fun i => Measure.map (localPointsHomeomorph K L n i).symm (mE i))
    (fun i hi => by
      let := hE i hi
      exact (localPointsHomeomorph K L n i).symm.isHaarMeasure_map _)
    (fun i => by
      cases i with
      | inl w => exact isOpen_univ
      | inr v => exact isOpen_localIntegralSubgroup K L n v)
    (fun i hi => by
      cases i with
      | inl w => exact False.elim (hi (hS w))
      | inr v => exact isCompact_localIntegralSubgroup K L n v)
    (htop K L n).1 (fun T => ((htop K L n).2 T).1)

theorem weilHaarFactors_coordinateMeasure_of_mem {i : Place K} (hi : i ∈ S) :
    (weilHaarFactors K L n S hS htop mE hE).coordinateMeasure
      (localPointsHomeomorph K L n i) = mE i := by
  unfold AdelicHaarFactors.coordinateMeasure weilHaarFactors
  rw [AdelicHaarFactors.ofLocalMeasures_localMeasure_of_mem _ _ _ _ _ _ _ _ _ _ hi]
  exact MeasurableEquiv.map_map_symm (localPointsHomeomorph K L n i).toHomeomorph.toMeasurableEquiv

end Weil

section GeneralLinear

variable (mF : ∀ i : Place K, Measure (GeneralLinear n (placeCompletion K i)))
  (hF : ∀ i ∈ S, (mF i).IsHaarMeasure)

/-- Haar data on the local factors of `GL_n`, extending the measures at `S`. -/
def glHaarFactors : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S :=
  AdelicHaarFactors.ofLocalMeasures K GLₙ _ S
    (fun i => Measure.map (localGLHomeomorph K n i).symm (mF i))
    (fun i hi => by
      let := hF i hi
      exact (localGLHomeomorph K n i).symm.isHaarMeasure_map _)
    (fun i => by
      cases i with
      | inl w => exact isOpen_univ
      | inr v => exact isOpen_glIntegralSubgroup K n v)
    (fun i hi => by
      cases i with
      | inl w => exact False.elim (hi (hS w))
      | inr v => exact isCompact_glIntegralSubgroup K n v)
    (isUniformlyIntegral_glIntegralFamily K n) (fun T => ((htop K L n).2 T).2)

theorem glHaarFactors_coordinateMeasure_of_mem {i : Place K} (hi : i ∈ S) :
    (glHaarFactors K L n S hS htop mF hF).coordinateMeasure
      (localGLHomeomorph K n i) = mF i := by
  unfold AdelicHaarFactors.coordinateMeasure glHaarFactors
  rw [AdelicHaarFactors.ofLocalMeasures_localMeasure_of_mem _ _ _ _ _ _ _ _ _ _ hi]
  exact MeasurableEquiv.map_map_symm (localGLHomeomorph K n i).toHomeomorph.toMeasurableEquiv

end GeneralLinear

omit [NumberField L] in
theorem weilCoordinateMeasure_unit {N : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S}
    (v : FinitePlace K) (hv : Sum.inr v ∉ S) :
    N.coordinateMeasure (localPointsHomeomorph K L n (.inr v))
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)) = 1 :=
  N.coordinateMeasure_unit _ _ rfl hv

theorem glCoordinateMeasure_unit {N : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S}
    (v : FinitePlace K) (hv : Sum.inr v ∉ S) :
    N.coordinateMeasure (localGLHomeomorph K n (.inr v))
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (show Subring (placeCompletion K (.inr v)) from (v.adicCompletionIntegers K).toSubring)) =
      1 :=
  N.coordinateMeasure_unit _ _ rfl hv

end Langlands.TraceFormula
