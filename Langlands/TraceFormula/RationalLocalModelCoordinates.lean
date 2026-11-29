import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.TraceFormula.GeneralLinearLocalOrbitalTransport
import Langlands.TraceFormula.RationalLocalGeneralLinear

/-! # Local group coordinates at rational norm-one points -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands AdelicGroupAutomorphism

universe u v w

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option hygiene false in
local notation "A" => FiniteCompletion K place

set_option hygiene false in
local notation "B" => LocalBaseChangeAlgebra K L (.inr place)

private local instance (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
    (place : FinitePlace K) :
    Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr place)

/-- The matrix coordinates of ordinary local points in a prescribed copy of the completion. -/
def ordinaryLocalModelCoordinates (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (place : FinitePlace K) {F : Type v} [CommRing F] [TopologicalSpace F]
    (eF : A ≃+* F) (hF : Continuous eF) (hF' : Continuous eF.symm) :
    PlaceGroupPoints K GLₙ (.inr place) ≃ₜ* GeneralLinear n F :=
  (localGLHomeomorph K n (.inr place)).trans (generalLinearRingEquiv eF hF hF')

/-- The matrix coordinates of Weil local points in a prescribed copy of the local algebra. -/
def twistedLocalModelCoordinates (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (place : FinitePlace K)
    {E : Type w} [CommRing E] [TopologicalSpace E]
    (eE : B ≃+* E) (hE : Continuous eE) (hE' : Continuous eE.symm) :
    PlaceGroupPoints K Wₙ (.inr place) ≃ₜ* GeneralLinear n E :=
  (localPointsHomeomorph K L n (.inr place)).trans (generalLinearRingEquiv eE hE hE')

/-- The coordinates intertwine the twists and identify the finite projections
of the rational norm-one points with the completed rational matrices. -/
def RationalLocalModelCoordinatesStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
    [FiniteDimensional K L] (globalTwist : L ≃ₐ[K] L) (n : ℕ) (place : FinitePlace K)
    (F : Type v) [Field F] [TopologicalSpace F]
    (E : Type w) [CommRing E] [TopologicalSpace E] [Algebra F E] (sigma : E ≃ₐ[F] E)
    (eF : A ≃+* F) (eE : B ≃+* E)
    (hF : Continuous eF) (hF' : Continuous eF.symm)
    (hE : Continuous eE) (hE' : Continuous eE.symm),
    (∀ x, eE (localGalois K L globalTwist (.inr place) x) = sigma (eE x)) →
    let ordinary := ordinaryLocalModelCoordinates K n place eF hF hF'
    let twisted := twistedLocalModelCoordinates K L n place eE hE hE'
    let localTwist := (Wₙ).affinePointsTarget
      (unitGaloisAut K L GLₙ globalTwist).asIso.hom (placeCompletion K (.inr place))
    (∀ x, ordinary.symm x = placeOne K GLₙ place (ordinary.symm x)) ∧
      (∀ x, twisted.symm (entrywiseAut sigma n x) = localTwist (twisted.symm x)) ∧
      (∀ gamma : GeneralLinear n K,
        let point := (GeneralLinearGroupPoints.rationalEquiv K n).symm gamma
        ordinary.symm (generalLinearRingEquiv eF hF hF'
          (Matrix.GeneralLinearGroup.map (algebraMap K A) gamma)) =
            normOneFinitePlaceProjection K GLₙ place (rationalNormOne K GLₙ point)) ∧
      (∀ delta : GeneralLinear n L,
        let point := (rationalWeilGLEquiv K L n).symm delta
        twisted.symm (generalLinearRingEquiv eE hE hE'
          (Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr place)).toRingHom delta)) =
            normOneFinitePlaceProjection K Wₙ place (rationalNormOne K Wₙ point))

set_option maxHeartbeats 2000000 in
theorem rationalLocalModelCoordinates : RationalLocalModelCoordinatesStatement.{u, v, w} := by
  intro K L _ _ _ _ _ globalTwist n place F _ _ E _ _ _ sigma eF eE hF hF' hE hE' hTwist
    ordinary twisted localTwist
  refine ⟨fun x => (placeOne_apply K n place (ordinary.symm x)).symm, ?_, ?_, ?_⟩
  · intro x
    apply twisted.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    let y := twisted.symm x
    calc
      entrywiseAut sigma n x = entrywiseAut sigma n (twisted y) :=
        congrArg (entrywiseAut sigma n) (twisted.apply_symm_apply x).symm
      _ = twisted (localTwist y) := by
        change entrywiseAut sigma n
          (generalLinearRingEquiv eE hE hE' (localPointsEquiv K L n (.inr place) y)) =
          generalLinearRingEquiv eE hE hE' (localPointsEquiv K L n (.inr place) (localTwist y))
        rw [localPointsEquiv_twist]
        exact (generalLinearRingEquiv_entrywiseAut (F := A) (F' := F)
          eE hE hE' hTwist _).symm
  · intro gamma point
    apply ordinary.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply congrArg (generalLinearRingEquiv eF hF hF')
    change Matrix.GeneralLinearGroup.map (algebraMap K A) gamma =
      localGLEquiv K n (.inr place) (atPlace K GLₙ (.inr place) (rational K GLₙ point))
    rw [localGLEquiv_atPlace_rational]
    exact congrArg (Matrix.GeneralLinearGroup.map (algebraMap K A))
      ((GeneralLinearGroupPoints.rationalEquiv K n).apply_symm_apply gamma).symm
  · intro delta point
    apply twisted.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply congrArg (generalLinearRingEquiv eE hE hE')
    change Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr place)).toRingHom delta =
      localPointsEquiv K L n (.inr place) (atPlace K Wₙ (.inr place) (rational K Wₙ point))
    rw [localPointsEquiv_atPlace_rational]
    exact congrArg (Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr place)).toRingHom)
      ((rationalWeilGLEquiv K L n).apply_symm_apply delta).symm

end Langlands.TraceFormula
