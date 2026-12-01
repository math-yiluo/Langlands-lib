import Langlands.JacquetLanglands.MatchingBaseChangeCentralizers
import Langlands.GroupScheme.FiniteAlgebraLocalPointTopology
import Langlands.Global.AdelesLocallyCompactProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.Global.AdelicDivisionPositiveCentre
import Langlands.Global.AdelicGLSplitCentreQuotient
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy

/-! # Centralizers of matching rational points in the full adelic groups -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.CentralSimple Langlands.JacquetLanglands

private def transportCentralizerEquiv {X Y : Type*} [Group X] [Group Y]
    (e : X ≃* Y) {x : X} {y : Y} (h : e x = y) :
    Subgroup.centralizer {x} ≃* Subgroup.centralizer {y} where
  toFun z := ⟨e z.val, by
    rw [Subgroup.mem_centralizer_singleton_iff, ← h, ← map_mul, ← map_mul]
    exact congrArg e (Subgroup.mem_centralizer_singleton_iff.mp z.property)⟩
  invFun z := ⟨e.symm z.val, by
    have h' : e.symm y = x := by rw [← h, e.symm_apply_apply]
    rw [Subgroup.mem_centralizer_singleton_iff, ← h', ← map_mul, ← map_mul]
    exact congrArg e.symm (Subgroup.mem_centralizer_singleton_iff.mp z.property)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  map_mul' z z' := Subtype.ext (e.map_mul z.val z'.val)

private def transportCentralizer {X Y : Type*} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ* Y) {x : X} {y : Y} (h : e x = y) :
    Subgroup.centralizer {x} ≃ₜ* Subgroup.centralizer {y} where
  toMulEquiv := transportCentralizerEquiv e.toMulEquiv h
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

section Principal

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (r : RationalGroupPoints F G)

/-- Principal points in the centralizer belong to the adelic centralizer. -/
def principalCentralizer :
    Subgroup.centralizer {r} →* Subgroup.centralizer {rational F G r} :=
  ((rational F G).comp (Subgroup.centralizer {r}).subtype).codRestrict _ fun x => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_mul]
    exact congrArg (rational F G) (Subgroup.mem_centralizer_singleton_iff.mp x.property)

theorem range_principalCentralizer [IsAffine G.X.left] :
    (principalCentralizer r).range =
      (rationalSubgroup F G).subgroupOf (Subgroup.centralizer {rational F G r}) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    have h := Subgroup.mem_centralizer_singleton_iff.mp x.property
    change (rational F G) y = x.val at hy
    rw [← hy, ← map_mul, ← map_mul] at h
    exact ⟨⟨y, Subgroup.mem_centralizer_singleton_iff.mpr (rational_injective F G h)⟩,
      Subtype.ext hy⟩

end Principal

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

local notation "R" => Adeles F
local notation "M" => Matrix (Fin n) (Fin n) F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

local instance matrixGroupIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance matrixGroupFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

local instance matrixTensorTopology : TopologicalSpace (R ⊗[F] M) := moduleTopology R _
local instance matrixTensorModuleTopology : IsModuleTopology R (R ⊗[F] M) := ⟨rfl⟩

private def matrixTensorChart : R ⊗[F] M ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) F R).symm.toRingEquiv) fun z => by
    change (matrixEquivTensor (Fin n) F R).symm (z ⊗ₜ[F] (1 : M)) =
      algebraMap R (Matrix (Fin n) (Fin n) R) z
    rw [matrixEquivTensor_apply_symm,
      Matrix.map_one _ (map_zero (algebraMap F R)) (map_one (algebraMap F R)),
      Algebra.algebraMap_eq_smul_one]

/-- The matrix group over the adeles, written as units of the scalar extension. -/
def adelicMatrixTensorHomeomorph : AdelicGroupPoints F G ≃ₜ* (R ⊗[F] M)ˣ := by
  let : IsModuleTopology R (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (IsModuleTopology R (Fin n → Fin n → R))
  have := IsModuleTopology.toContinuousAdd R (R ⊗[F] M)
  let t : (R ⊗[F] M) ≃ₜ* Matrix (Fin n) (Fin n) R :=
    { (matrixTensorChart F n).toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (matrixTensorChart F n).toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        (matrixTensorChart F n).symm.toLinearMap }
  exact (GeneralLinearGroupPoints.adelicHomeomorph F n).trans (Units.mapContinuousMulEquiv t.symm)

@[simp]
theorem adelicMatrixTensorHomeomorph_rational (r : RationalGroupPoints F G) :
    adelicMatrixTensorHomeomorph F n (rational F G r) =
      extendUnit (F := F) R (GeneralLinearGroupPoints.rationalEquiv F n r) := by
  let t := Units.mapEquiv (matrixTensorChart F n).toRingEquiv.toMulEquiv
  apply t.injective
  change t (t.symm (GeneralLinearGroupPoints.adelicHomeomorph F n (rational F G r))) = _
  rw [MulEquiv.apply_symm_apply, GeneralLinearGroupPoints.adelicHomeomorph_rational]
  apply Units.ext
  change ((GeneralLinearGroupPoints.rationalEquiv F n r).val).map (algebraMap F R) =
    (matrixEquivTensor (Fin n) F R).symm
      ((1 : R) ⊗ₜ[F] (GeneralLinearGroupPoints.rationalEquiv F n r).val)
  rw [matrixEquivTensor_apply_symm, one_smul]

theorem adelicMatrixTensorHomeomorph_scalar (x : AdelicGroupPoints F G) (t : Ideles F)
    (hx : GeneralLinearGroupPoints.adelicHomeomorph F n x = AdelicGL.scalar F n t) :
    adelicMatrixTensorHomeomorph F n x =
      Units.map (algebraMap R (R ⊗[F] M)).toMonoidHom t := by
  let e := Units.mapEquiv (matrixTensorChart F n).toRingEquiv.toMulEquiv
  apply e.injective
  change e (e.symm (GeneralLinearGroupPoints.adelicHomeomorph F n x)) = _
  rw [MulEquiv.apply_symm_apply, hx]
  apply Units.ext
  change Matrix.scalar (Fin n) t.val = (matrixTensorChart F n) (algebraMap R (R ⊗[F] M) t.val)
  rw [AlgEquiv.commutes]
  rfl

variable (A : Type) [DivisionRing A] [Algebra F A] [FiniteDimensional F A]

local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance divisionTensorTopology : TopologicalSpace (R ⊗[F] A) := moduleTopology R _
local instance divisionTensorModuleTopology : IsModuleTopology R (R ⊗[F] A) := ⟨rfl⟩

/-- Actual adelic points of the division group are tensor units with the module topology. -/
def adelicDivisionTensorHomeomorph : AdelicGroupPoints F D ≃ₜ* (R ⊗[F] A)ˣ := by
  have := adeles_locallyCompactSpace F
  have := adeles_secondCountableTopology F
  have := adeles_t2Space F
  have : Nontrivial R := (AdeleRing.algebraMap_injective (𝓞 F) F).nontrivial
  exact FiniteAlgebraUnits.pointChartHomeomorph (Module.finBasis F A) R
    (AlgEquiv.refl : R ⊗[F] A ≃ₐ[R] R ⊗[F] A)

@[simp]
theorem adelicDivisionTensorHomeomorph_rational (r : RationalGroupPoints F D) :
    adelicDivisionTensorHomeomorph F A (rational F D r) =
      extendUnit (F := F) R (finiteAlgebraRationalUnit r) := by
  let f : F →ₐ[F] R := Algebra.ofId F R
  change FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F R)
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op ≫ r) = _
  rw [FiniteAlgebraUnits.affinePointsEquiv_naturality]
  apply Units.ext
  let x := (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F) r).val
  change Algebra.TensorProduct.map f (AlgHom.id F A) x =
    (1 : R) ⊗ₜ[F] Algebra.TensorProduct.lid F A x
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
      change algebraMap F R s ⊗ₜ[F] a = (1 : R) ⊗ₜ[F] (s • a)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have hs : algebraMap F R s = (s : F) • (1 : R) := Algebra.algebraMap_eq_smul_one s
      exact congrArg (fun z : R => z ⊗ₜ[F] a) hs
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

theorem adelicDivisionTensorHomeomorph_scalar (t : Ideles F) :
    adelicDivisionTensorHomeomorph F A (divisionAdelicScalar F A t) =
      Units.map (algebraMap R (R ⊗[F] A)).toMonoidHom t :=
  MulEquiv.apply_symm_apply (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (CommAlgCat.of F R)) _

variable [Algebra.IsCentral F A]

/-- The rational points correspond in their matrix and division algebra charts. -/
def IsMatchingRationalPair (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D) : Prop :=
  Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r')

/-- The algebraic matching equivalence on rational point centralizers. -/
def matchingRationalCentralizerEquiv (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (h : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r')) :
    Subgroup.centralizer {r} ≃* Subgroup.centralizer {r'} :=
  (transportCentralizerEquiv (GeneralLinearGroupPoints.rationalEquiv F n) (x := r) rfl).trans
    ((elementCentralizerUnits (F := F) (GeneralLinearGroupPoints.rationalEquiv F n r)).symm.trans
      ((Units.mapEquiv h.centralizerAlgebraEquiv.toRingEquiv.toMulEquiv).trans
        ((elementCentralizerUnits (F := F) (finiteAlgebraRationalUnit r')).trans
          (transportCentralizerEquiv (finiteAlgebraRationalUnitEquiv F A) (x := r') rfl).symm)))

/-- The centralizers of matching rational points in the full adelic groups are
isomorphic as topological groups. -/
def matchingAdelicCentralizerHomeomorph (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (h : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r')) :
    Subgroup.centralizer {rational F G r} ≃ₜ* Subgroup.centralizer {rational F D r'} :=
  (transportCentralizer (adelicMatrixTensorHomeomorph F n) (adelicMatrixTensorHomeomorph_rational F n r)).trans
    ((h.baseChangeCentralizerHomeomorph (Adeles F)).trans
      (transportCentralizer (adelicDivisionTensorHomeomorph F A)
        (adelicDivisionTensorHomeomorph_rational F A r')).symm)

/-- Matching adelic centralizers preserve the principal rational points. -/
theorem matchingAdelicCentralizerHomeomorph_principal (r : RationalGroupPoints F G)
    (r' : RationalGroupPoints F D)
    (h : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r'))
    (x : Subgroup.centralizer {r}) :
    matchingAdelicCentralizerHomeomorph F n A r r' h (principalCentralizer r x) =
      principalCentralizer r' (matchingRationalCentralizerEquiv F n A r r' h x) := by
  let a := GeneralLinearGroupPoints.rationalEquiv F n r
  let a' := finiteAlgebraRationalUnit r'
  let eG := transportCentralizer (adelicMatrixTensorHomeomorph F n)
    (adelicMatrixTensorHomeomorph_rational F n r)
  let eD := transportCentralizer (adelicDivisionTensorHomeomorph F A)
    (adelicDivisionTensorHomeomorph_rational F A r')
  let eGq := transportCentralizerEquiv (GeneralLinearGroupPoints.rationalEquiv F n) (x := r) (y := a) rfl
  let eDq := transportCentralizerEquiv (finiteAlgebraRationalUnitEquiv F A) (x := r') (y := a') rfl
  let z := (elementCentralizerUnits (F := F) a).symm (eGq x)
  let z' := Units.mapEquiv h.centralizerAlgebraEquiv.toRingEquiv.toMulEquiv z
  let y := eDq.symm (elementCentralizerUnits (F := F) a' z')
  have hGx : eG (principalCentralizer r x) =
      baseChangeElementCentralizerUnits (F := F) R a (extendUnit (F := F) R z) := by
    apply Subtype.ext
    change adelicMatrixTensorHomeomorph F n (rational F G x.val) = _
    rw [adelicMatrixTensorHomeomorph_rational, baseChangeElementCentralizerUnits_extend]
    change extendUnit (F := F) R (eGq x).val =
      extendUnit (F := F) R ((elementCentralizerUnits (F := F) a)
        ((elementCentralizerUnits (F := F) a).symm (eGq x))).val
    rw [MulEquiv.apply_symm_apply]
  have hDy : (eD (principalCentralizer r' y)).val =
      extendUnit (F := F) R (elementCentralizerUnits (F := F) a' z').val := by
    change adelicDivisionTensorHomeomorph F A (rational F D y.val) = _
    rw [adelicDivisionTensorHomeomorph_rational]
    change extendUnit (F := F) R (eDq (eDq.symm (elementCentralizerUnits (F := F) a' z'))).val = _
    rw [MulEquiv.apply_symm_apply]
  apply eD.injective
  change eD (eD.symm (h.baseChangeCentralizerHomeomorph R (eG (principalCentralizer r x)))) =
    eD (principalCentralizer r' y)
  rw [ContinuousMulEquiv.apply_symm_apply, hGx]
  apply Subtype.ext
  rw [hDy]
  exact h.baseChangeCentralizerEquiv_extend R z

/-- The full adelic matching equivalence carries the rational centralizer subgroup
onto its counterpart. -/
theorem matchingAdelicCentralizerHomeomorph_map_rational (r : RationalGroupPoints F G)
    (r' : RationalGroupPoints F D)
    (h : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r')) :
    ((rationalSubgroup F G).subgroupOf (Subgroup.centralizer {rational F G r})).map
      (matchingAdelicCentralizerHomeomorph F n A r r' h).toMonoidHom =
        (rationalSubgroup F D).subgroupOf (Subgroup.centralizer {rational F D r'}) := by
  rw [← range_principalCentralizer r, ← range_principalCentralizer r']
  let e := matchingAdelicCentralizerHomeomorph F n A r r' h
  let eQ := matchingRationalCentralizerEquiv F n A r r' h
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨eQ x, (matchingAdelicCentralizerHomeomorph_principal F n A r r' h x).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨principalCentralizer r (eQ.symm y), ⟨eQ.symm y, rfl⟩, ?_⟩
    change e (principalCentralizer r (eQ.symm y)) = principalCentralizer r' y
    rw [show e (principalCentralizer r (eQ.symm y)) =
      principalCentralizer r' (eQ (eQ.symm y)) from
      matchingAdelicCentralizerHomeomorph_principal F n A r r' h _,
      eQ.apply_symm_apply]

/-- Matching full adelic centralizers identify the scalar ideles. -/
theorem matchingAdelicCentralizerHomeomorph_scalar (r : RationalGroupPoints F G)
    (r' : RationalGroupPoints F D)
    (h : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r'))
    (x : Subgroup.centralizer {rational F G r}) (t : Ideles F)
    (hx : GeneralLinearGroupPoints.adelicHomeomorph F n x.val = AdelicGL.scalar F n t) :
    (matchingAdelicCentralizerHomeomorph F n A r r' h x).val = divisionAdelicScalar F A t := by
  let eG := transportCentralizer (adelicMatrixTensorHomeomorph F n)
    (adelicMatrixTensorHomeomorph_rational F n r)
  let eD := transportCentralizer (adelicDivisionTensorHomeomorph F A)
    (adelicDivisionTensorHomeomorph_rational F A r')
  apply (adelicDivisionTensorHomeomorph F A).injective
  change (eD (eD.symm (h.baseChangeCentralizerHomeomorph R (eG x)))).val = _
  rw [ContinuousMulEquiv.apply_symm_apply, adelicDivisionTensorHomeomorph_scalar]
  exact h.baseChangeCentralizerEquiv_scalar R t (eG x)
    (adelicMatrixTensorHomeomorph_scalar F n x.val t hx)

/-- The matching homeomorphism identifies the canonical positive centre inside the
full adelic centralizers. -/
theorem matchingAdelicCentralizerHomeomorph_map_positive (hn : 0 < n)
    (hD : IsConnectedReductive D) (r : RationalGroupPoints F G) (r' : RationalGroupPoints F D)
    (h : Corresponds F A (GeneralLinearGroupPoints.rationalEquiv F n r) (finiteAlgebraRationalUnit r')) :
    ((RestrictionSplitCentre.canonicalSubgroup F G).subgroupOf
      (Subgroup.centralizer {rational F G r})).map (matchingAdelicCentralizerHomeomorph F n A r r' h).toMonoidHom =
      (RestrictionSplitCentre.canonicalSubgroup F D).subgroupOf (Subgroup.centralizer {rational F D r'}) := by
  rw [canonicalSubgroup_division_eq_positiveScalar F A hD (fun z hz => isUnit_iff_ne_zero.mpr hz)]
  let e := matchingAdelicCentralizerHomeomorph F n A r r' h
  let c := GeneralLinearGroupPoints.adelicHomeomorph F n
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (GeneralLinearGroupPoints.mem_splitCentre_iff F n hn x.val).mpr hx
    obtain ⟨t, ⟨a, ha⟩, ht⟩ := hx'
    change PositiveRealIdeles.full F a = t at ha
    subst t
    exact ⟨a, (matchingAdelicCentralizerHomeomorph_scalar F n A r r' h x _ ht.symm).symm⟩
  · rintro ⟨a, ha⟩
    let t := PositiveRealIdeles.full F a
    let z := c.symm (AdelicGL.scalar F n t)
    have hz : c z = AdelicGL.scalar F n t := c.apply_symm_apply _
    have hz' : z ∈ Subgroup.centralizer {rational F G r} := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply c.injective
      rw [map_mul, map_mul, hz]
      exact Matrix.GeneralLinearGroup.scalar_commute t (c (rational F G r))
    have hz'' : z ∈ RestrictionSplitCentre.canonicalSubgroup F G :=
      (GeneralLinearGroupPoints.mem_splitCentre_iff F n hn z).mp
        ⟨t, ⟨a, rfl⟩, hz.symm⟩
    refine ⟨⟨z, hz'⟩, hz'', ?_⟩
    apply Subtype.ext
    exact (matchingAdelicCentralizerHomeomorph_scalar F n A r r' h ⟨z, hz'⟩ t hz).trans ha

end Langlands.TraceFormula
