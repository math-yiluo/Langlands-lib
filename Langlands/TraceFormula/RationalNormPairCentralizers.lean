import Langlands.TraceFormula.WeilAdelicLocalCoordinates
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.TraceFormula.GeneralLinearBaseChangeCentralizerEquiv
import Langlands.TraceFormula.AdelicRegularCentralizer
import Langlands.TraceFormula.GeneralLinearOrdinaryOrbitIsolation

/-! # The norm-one representatives of a rational pair and their centralizers -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.JacquetLanglands
open AdelicGroupAutomorphism
open scoped FiniteExtension InfiniteExtension NumberField.LiesOver

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4200

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "Φ" => cyclicWeilAdelicMap K L n

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two rational point comparisons are compatible with the adelic Weil
comparison in the same coordinates used by the local tensor factors. -/
theorem cyclicWeilAdelicMap_rationalPoint (q : RationalGroupPoints K W) :
    Φ (rational K W q) = AdelicGL.rational L n (rationalWeilGLEquiv K L n q) := by
  let delta := rationalWeilGLEquiv K L n q
  let x := rational K W q
  apply Units.ext
  apply Matrix.ext
  intro a b
  apply Prod.ext
  · funext w
    let v := w.comap (algebraMap K L)
    let w' : InfinitePlacesAbove L v := ⟨w, ⟨rfl⟩⟩
    have h := cyclicWeilAdelicMap_infiniteProjection K L n v w' x
    rw [show x = rational K W q from rfl, localPointsEquiv_atPlace_rational] at h
    have hEntry := congrArg (fun y : Langlands.GeneralLinear n w.Completion => y a b) h
    change (Φ x a b).1 w = infiniteTensorMap (L := L) v
      ((1 : v.Completion) ⊗ₜ[K] delta a b) w' at hEntry
    rw [infiniteTensorMap_one_tmul] at hEntry
    exact hEntry
  · apply FiniteAdeleRing.ext
    intro w
    let v := w.under (𝓞 K)
    let w' : FinitePlacesAbove L v := ⟨w, liesOver_under w⟩
    have h := cyclicWeilAdelicMap_finiteProjection K L n v w' x
    rw [show x = rational K W q from rfl, localPointsEquiv_atPlace_rational] at h
    have hEntry := congrArg (fun y : FiniteLocalGL L n w => y a b) h
    change (Φ x a b).2 w = finiteTensorMap (L := L) v
      ((1 : FiniteCompletion K v) ⊗ₜ[K] delta a b) w' at hEntry
    rw [finiteTensorMap_one_tmul] at hEntry
    exact hEntry

/-- An associated rational pair that is elliptic at an ordinary finite place
has the stated matrix coordinates, norm relation and commutative norm-one centralizers. -/
def RationalNormPairCentralizersStatement : Prop :=
  ∀ (sigma : L ≃ₐ[K] L) (degree : ℕ), IsCyclicAlgebra sigma degree →
    ∀ (delta : Langlands.GeneralLinear n L) (gamma : Langlands.GeneralLinear n K),
    IsNormAssociated sigma degree delta gamma → IsRegularSemisimple gamma →
    ∀ (v : FinitePlace K),
      IsRegularElliptic (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) gamma) →
    let qG := (GeneralLinearGroupPoints.rationalEquiv K n).symm gamma
    let qW := (rationalWeilGLEquiv K L n).symm delta
    let rG : rationalNormOneSubgroup K G := ⟨rationalNormOne K G qG, ⟨qG, rfl⟩⟩
    let rW : rationalNormOneSubgroup K W := ⟨rationalNormOne K W qW, ⟨qW, rfl⟩⟩
    let θ := (normOneAut K (unitGaloisAut K L G sigma)).toMonoidHom
    Φ ((rW : normOneSubgroup K W) : AdelicGroupPoints K W) = AdelicGL.rational L n delta ∧
    GeneralLinearGroupPoints.adelicHomeomorph K n ((rG : normOneSubgroup K G) : AdelicGroupPoints K G) =
      AdelicGL.rational K n gamma ∧
    BaseChangeNormRelated sigma degree (rW : normOneSubgroup K W) (rG : normOneSubgroup K G) ∧
    (∀ x y : twistedCentralizer (MonoidHom.id (normOneSubgroup K G)) (rG : normOneSubgroup K G),
      x * y = y * x) ∧
    ∀ x y : twistedCentralizer θ (rW : normOneSubgroup K W), x * y = y * x

private theorem centralizer_mul_comm_of_equiv {A B : Type*} [Mul A] [Mul B] (e : A ≃* B)
    (h : ∀ b b' : B, b * b' = b' * b) (x x' : A) : x * x' = x' * x :=
  e.injective ((e.map_mul x x').trans ((h (e x) (e x')).trans (e.map_mul x' x).symm))

omit [NumberField K] [NumberField L] in
private theorem rationalPairWeilAffine : IsAffine (W).X.left := inferInstance

omit [NumberField K] [NumberField L] in
private theorem rationalPairWeilFiniteType : LocallyOfFiniteType (W).X.hom := inferInstance

attribute [local irreducible] normOneSubgroup rationalNormOneSubgroup normOneAut unitGaloisAut
  twistedCentralizer AffineWeil.corepresentableBy AffineWeil.tensorFunctor
  Global.AdelicGroupPoints.topologicalSpace

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

attribute [local instance] rationalPairWeilAffine rationalPairWeilFiniteType

theorem rationalNormPairCentralizers : RationalNormPairCentralizersStatement K L n := by
  intro sigma degree hCyclic delta gamma hAssoc hRegular v hElliptic qG qW rG rW θ
  have hCoordW : Φ ((rW : normOneSubgroup K W) : AdelicGroupPoints K W) = AdelicGL.rational L n delta := by
    change Φ (rational K W qW) = _
    rw [cyclicWeilAdelicMap_rationalPoint K L n]
    exact congrArg (AdelicGL.rational L n) ((rationalWeilGLEquiv K L n).apply_symm_apply delta)
  have hCoordG : GeneralLinearGroupPoints.adelicHomeomorph K n
      ((rG : normOneSubgroup K G) : AdelicGroupPoints K G) = AdelicGL.rational K n gamma := by
    change GeneralLinearGroupPoints.adelicHomeomorph K n (rational K G qG) = _
    rw [GeneralLinearGroupPoints.adelicHomeomorph_rational]
    exact congrArg (AdelicGL.rational K n) ((GeneralLinearGroupPoints.rationalEquiv K n).apply_symm_apply gamma)
  have hNorm : BaseChangeNormRelated sigma degree (rW : normOneSubgroup K W) (rG : normOneSubgroup K G) :=
    (baseChangeNormRelated_iff sigma degree (rW : normOneSubgroup K W) (rG : normOneSubgroup K G)
      hCoordW hCoordG).mpr hAssoc
  have hEllG : IsRegularElliptic (FiniteAdelicGL.localProjection K n v (AdelicGL.finite K n
      (GeneralLinearGroupPoints.adelicHomeomorph K n ((rG : normOneSubgroup K G) : AdelicGroupPoints K G)))) := by
    rw [hCoordG, localProjection_finite_rational]
    exact hElliptic
  have hCommG := generalLinearRegularCentralizerCommutative K n v rG hEllG
  refine ⟨hCoordW, hCoordG, hNorm, hCommG, ?_⟩
  refine Exists.elim hNorm fun y hy => ?_
  refine Exists.elim (exists_baseChangeCentralizerEquiv (n := n) hCyclic
    rW.val rG.val (a := delta) (b := gamma) (y := y) hCoordW hCoordG hy hRegular) fun e _ => ?_
  exact centralizer_mul_comm_of_equiv e.toMulEquiv hCommG

end Langlands.TraceFormula
