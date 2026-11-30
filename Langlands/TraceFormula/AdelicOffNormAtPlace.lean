import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizer
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.RankinSelberg.UnipotentClassDecomposition
import Langlands.TraceFormula.AdelicPlaceFactorization
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingStatement
import Langlands.TraceFormula.TwistedOrbitalPrescribedFactor

/-! # Vanishing of adelic orbital integrals from one non-norm place -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.Global.RankinSelbergGlobal.UnipotentClass (prodCongr)

namespace Langlands.TraceFormula

open scoped PlaceCompletion

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable {K L : Type u} [Field K] [NumberField K] [Field L] [Algebra K L] {n l : ℕ}

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
local notation "AG" => AdelicGroupPoints K G

set_option maxRecDepth 2200 in
set_option maxHeartbeats 1500000 in
/-- The ordinary orbital integral of a factored adelic test vanishes when
the coordinate at one place is regular semisimple and outside the norm image
and the local factor has vanishing orbital integrals there. -/
theorem adelicOrbitalIntegral_eq_zero_of_place_offNorm
    (σ : L ≃ₐ[K] L) (S : Finset (Place K)) (i : Place K) [Decidable (i ∈ S)]
    (fLocal : (j : Place K) → PlaceGroupPoints K G j → ℂ) (f : AG → ℂ)
    (hf : IsAdelicFactorization K S fLocal (glIntegralFamily K n) f)
    (μi : Measure (GeneralLinear n (placeCompletion K i))) [μi.IsHaarMeasure]
    (hvan : VanishesOffNorms (localGalois K L σ i) l μi
      ((if i ∈ S then fLocal i else (glIntegralFamily K n i : Set _).indicator 1) ∘
        (localGLEquiv K n i).symm))
    (δ : AG)
    (hreg : IsRegularSemisimple (localGLEquiv K n i (atPlace K G i δ)))
    (hnorm : ¬ IsNorm (localGalois K L σ i) l (localGLEquiv K n i (atPlace K G i δ)))
    (μG : Measure AG) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    [mQ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id AG) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id AG) δ))]
    (μC : Measure (twistedCentralizer (MonoidHom.id AG) δ))
    [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : @Measure (LeftQuotient (twistedCentralizer (MonoidHom.id AG) δ)) mQ)
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id AG) δ) μG μC ν) :
    orbitalIntegral δ ν f = 0 := by
  let F := GeneralLinear n (placeCompletion K i)
  let P := MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (atPlace K G i))
  let e := localGLHomeomorph K n i
  let D₀ := adelicPlaceDecomposition K G i
  let D : F × P ≃ₜ* AG := (prodCongr e.symm (ContinuousMulEquiv.refl P)).trans D₀
  have hcoordinate : (D.symm δ).1 = localGLEquiv K n i (atPlace K G i δ) := rfl
  let fi : F → ℂ :=
    (if i ∈ S then fLocal i else (glIntegralFamily K n i : Set _).indicator 1) ∘
      (localGLEquiv K n i).symm
  obtain ⟨g, hg⟩ := exists_factorization_atPlace K G i S fLocal (glIntegralFamily K n) f hf
  have hfactor : f = fun x => fi (D.symm x).1 * g (D.symm x).2 := by
    funext x
    let p := (e.symm (D.symm x).1, (D.symm x).2)
    have hp : D₀ p = x := D.apply_symm_apply x
    have hx := hg p
    change f (D₀ p) = fi (D.symm x).1 * g (D.symm x).2 at hx
    rwa [hp] at hx
  have hP : IsClosed (P : Set AG) :=
    isClosed_singleton.preimage (atPlace K G i).continuous
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set AG)
  let : BorelSpace P := Subtype.borelSpace (· ∈ P)
  let : SecondCountableTopology (PlaceGroupPoints K G i) :=
    PlaceGroupPoints.secondCountableTopology K G i
  let : LocallyCompactSpace F := e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology F := e.symm.toHomeomorph.secondCountableTopology
  let : μi.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μi
  let : μi.IsMulRightInvariant := generalLinear_haar_rightInvariant (placeCompletion K i) n μi
  let C₁ := glCentralizer (D.symm δ).1
  let C₂ := twistedCentralizer (MonoidHom.id P) (D.symm δ).2
  have h₁ : IsClosed (C₁ : Set F) :=
    isClosed_twistedCentralizer (MonoidHom.id F) continuous_id _
  have h₂ : IsClosed (C₂ : Set P) :=
    isClosed_twistedCentralizer (MonoidHom.id P) continuous_id _
  have hC : IsClosed (twistedCentralizer (MonoidHom.id AG) δ : Set AG) :=
    isClosed_twistedCentralizer (MonoidHom.id AG) continuous_id δ
  let : LocallyCompactSpace C₁ := h₁.locallyCompactSpace
  let : BorelSpace C₁ := Subtype.borelSpace (· ∈ C₁)
  let μ₁ : Measure C₁ := Measure.haar
  let : μ₁.IsMulRightInvariant := ⟨fun t => by
    have heq : (· * t) = (t * ·) := funext fun s =>
      glCentralizer_mul_comm (hcoordinate.symm ▸ hreg) s t
    rw [heq, map_mul_left_eq_self]⟩
  obtain ⟨ν₁, hν₁⟩ := compatibleMeasureExists C₁ h₁ μi μ₁
  have hzero : orbitalIntegral (D.symm δ).1 ν₁ fi = 0 :=
    hvan _ (hcoordinate.symm ▸ hreg) (hcoordinate.symm ▸ hnorm) μ₁ ν₁ hν₁
  obtain ⟨_, hprod⟩ := twistedOrbitalIntegral_product_of_prescribedHaar
    D (MonoidHom.id F) (MonoidHom.id P) (MonoidHom.id AG) (fun _ => rfl) δ
    h₁ h₂ hC μi μG μ₁ μC ν₁ ν hν₁ hν
  rw [hfactor]
  change twistedOrbitalIntegral (MonoidHom.id AG) δ ν _ = 0
  rw [hprod fi g, show twistedOrbitalIntegral (MonoidHom.id F) (D.symm δ).1 ν₁ fi = 0 from hzero,
    zero_mul]

end Langlands.TraceFormula
