import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.TraceFormula.LocalIntegralProduct
import Langlands.Global.AdelicFunctoriality.IdeleNormLift
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.GroupScheme.Dynamic.GeneralLinearBaseChange

/-! # Coordinates of an adelic general linear point under Weil restriction -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj TensorProduct FiniteExtension NumberField.LiesOver InfiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1400000

local instance (F : Type u) [Field F] (n : ℕ) : IsAffine (cyclicBaseGroup F n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) : Smooth (cyclicBaseGroup F n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- The evaluation of the completed tensor algebra at one finite place of the extension. -/
def finiteWeilCoefficient (v : FinitePlace K) (w : FinitePlacesAbove L v) :
    LocalBaseChangeAlgebra K L (.inr v) →+* w.1.adicCompletion L :=
  (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
    (finiteTensorMap (L := L) v).toRingHom

/-- The evaluation of the completed tensor algebra at one infinite place of the extension. -/
def infiniteWeilCoefficient (v : InfinitePlace K) (w : InfinitePlacesAbove L v) :
    LocalBaseChangeAlgebra K L (.inl v) →+* w.1.Completion :=
  (Pi.evalRingHom (fun q : InfinitePlacesAbove L v => q.1.Completion) w).comp
    (infiniteTensorMap (L := L) v).toRingHom

private def tensorProjection (v : Place K) :
    L ⊗[K] Adeles K →+* LocalBaseChangeAlgebra K L v :=
  (localSwap K L v).toRingHom.comp
    (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K v)).toRingHom

omit [NumberField L] in
private theorem tensorProjection_tmul (v : Place K) (a : L) (x : Adeles K) :
    tensorProjection K L v (a ⊗ₜ[K] x) = adeleProjection K v x ⊗ₜ[K] a := by
  unfold tensorProjection
  rw [RingHom.comp_apply]
  rfl

private theorem finiteWeilCoefficient_tensorProjection (v : FinitePlace K)
    (w : FinitePlacesAbove L v) (t : L ⊗[K] Adeles K) :
    adeleProjection L (.inr w.1) (numberFieldAdeleTensorMap K L t) =
      finiteWeilCoefficient K L v w (tensorProjection K L (.inr v) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [tensorProjection_tmul, adeleProjection_inr,
      numberFieldAdeleTensorMap_tmul_finite]
    change algebraMap L (w.1.adicCompletion L) a * _ =
      finiteTensorMap (L := L) v (x.2 v ⊗ₜ[K] a) w
    rw [finiteTensorMap_tmul, completionMap_under_eq v w.1 x.2, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem infiniteWeilCoefficient_tensorProjection (v : InfinitePlace K)
    (w : InfinitePlacesAbove L v) (t : L ⊗[K] Adeles K) :
    adeleProjection L (.inl w.1) (numberFieldAdeleTensorMap K L t) =
      infiniteWeilCoefficient K L v w (tensorProjection K L (.inl v) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [tensorProjection_tmul, adeleProjection_inl,
      numberFieldAdeleTensorMap_tmul_infinite]
    change algebraMap L w.1.Completion a * _ =
      infiniteTensorMap (L := L) v (x.1 v ⊗ₜ[K] a) w
    rw [infiniteTensorMap_tmul, infiniteCompletionMap_comap_eq v w.1 x.1, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem baseChange_affineEntry {R S : CommRingCat.{u}} (b : Spec S ⟶ Spec R)
    (n : ℕ) (A : CommAlgCat S)
    (x : (algSpec S).obj (op A) ⟶
      ((GroupScheme.baseChange b).obj (GeneralLinear.groupScheme (Fin n) R)).X)
    (i j : Fin n) :
    GeneralLinear.affinePointsEquiv (Fin n) S A
        (x ≫ (GeneralLinear.baseChangeIso (Fin n) b).hom.hom.hom) i j =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((x.left ≫ pullback.fst (GeneralLinear.groupScheme (Fin n) R).X.hom b).appTop
          (GeneralLinear.entrySection (Fin n) R i j)) := by
  let T := (algSpec S).obj (op A)
  let y := x ≫ (GeneralLinear.baseChangeIso (Fin n) b).hom.hom.hom
  have h := congrArg (fun g : GL (Fin n) A => g i j)
    (Corepresented.map_affineSectionsIso_pointsEquiv (GeneralLinear.functor (Fin n) S)
      (GeneralLinear.corepresentableBy (Fin n) S) A y)
  change (Corepresented.affineSectionsIso A).hom.hom.toRingHom
      (GeneralLinear.pointsEquiv (Fin n) S T y i j) =
      GeneralLinear.affinePointsEquiv (Fin n) S A y i j at h
  rw [← h, Corepresented.affineSectionsIso_hom_ringHom]
  dsimp only [y]
  rw [GeneralLinear.pointsEquiv_comp_baseChangeIso_hom,
    GeneralLinear.pointsEquiv_apply_apply, baseChangePointsEquiv_left]
  rfl

variable [FiniteDimensional K L] (n : ℕ)

local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "BC" => AffineWeil.unitBaseChange K L G

private def tensorMatrix (g : AdelicGroupPoints K W) : GL (Fin n) (L ⊗[K] Adeles K) :=
  GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) _
    (AffineWeil.unitGroundPointsEquiv K L G (CommAlgCat.of K (Adeles K)) g)

set_option maxHeartbeats 4000000 in
private theorem cyclicWeilAdelicMap_entry (g : AdelicGroupPoints K W) (i j : Fin n) :
    cyclicWeilAdelicMap K L n g i j = numberFieldAdeleTensorMap K L (tensorMatrix K L n g i j) := by
  let b := Spec.algebraMap K L
  let p := AffineWeil.unitGroundPointsEquiv K L G (CommAlgCat.of K (Adeles K)) g
  let f := CommRingCat.ofHom (numberFieldAdeleTensorMap K L).toRingHom
  unfold cyclicWeilAdelicMap
  rw [AdelicGaloisUnit.weilAdelicEquiv_eq, AdelicGaloisUnit.tensorAdelicEquiv_apply]
  change GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L) (CommAlgCat.of L (Adeles L))
    (((BC).affinePointMap (CommAlgCat.ofHom (numberFieldAdeleTensorMap K L))
      (affinePointsBaseChangeMulEquiv K L (L ⊗[K] Adeles K) G p)) ≫
        (GeneralLinear.baseChangeIso (Fin n) b).hom.hom.hom) i j = _
  rw [baseChange_affineEntry]
  change (Scheme.ΓSpecIso (CommRingCat.of (Adeles L))).hom
    (((Spec.map f ≫ (affinePointsBaseChangeMulEquiv K L (L ⊗[K] Adeles K) G p).left) ≫
      pullback.fst (G).X.hom b).appTop (GeneralLinear.entrySection (Fin n) (CommRingCat.of K) i j)) = _
  rw [Category.assoc, affinePointsBaseChangeMulEquiv_eq_ringPoint,
    ringPointBaseChangeEquiv_left_fst, Scheme.Hom.comp_appTop]
  rw [tensorMatrix, GeneralLinear.affinePointsEquiv_entry_evaluation]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) _

omit [NumberField L] in
private theorem localPointsEquiv_entry (g : AdelicGroupPoints K W) (v : Place K) (i j : Fin n) :
    localPointsEquiv K L n v (AdelicGroupPoints.atPlace K W v g) i j =
      tensorProjection K L v (tensorMatrix K L n g i j) := by
  let a := adeleProjection K v
  let t := Algebra.TensorProduct.lTensor (S := L) L a
  let p := AffineWeil.unitGroundPointsEquiv K L G (CommAlgCat.of K (Adeles K)) g
  have h : AffineWeil.unitGroundPointsEquiv K L G (placeCompletion K v)
      (AdelicGroupPoints.atPlace K W v g) =
      (G).affinePointMap (CommAlgCat.ofHom (t.restrictScalars K)) p := by
    let e := affinePointsBaseChangeMulEquiv K L (L ⊗[K] placeCompletion K v) G
    apply e.injective
    change e (e.symm (AffineWeil.pointsEquiv K L BC (placeCompletion K v)
      ((W).affinePointMap (CommAlgCat.ofHom a) g))) = _
    rw [MulEquiv.apply_symm_apply]
    change _ = affinePointsBaseChangeMulEquiv K L (L ⊗[K] placeCompletion K v) G _
    rw [← affinePointsBaseChangeMulEquiv_naturality]
    change _ = (BC).affinePointMap (CommAlgCat.ofHom t)
      (affinePointsBaseChangeMulEquiv K L (L ⊗[K] Adeles K) G p)
    dsimp only [p, AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply]
    rw [MulEquiv.apply_symm_apply]
    exact AffineWeil.pointsEquiv_naturality K L BC a g
  change localSwap K L v (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) _
    (AffineWeil.unitGroundPointsEquiv K L G (placeCompletion K v)
      (AdelicGroupPoints.atPlace K W v g)) i j) = _
  rw [h, GroupScheme.affinePointMap_apply, GeneralLinear.affinePointsEquiv_naturality]
  rfl

/-- The upper finite projection of an adelic Weil point is the corresponding
completion coordinate of its local tensor matrix. -/
theorem cyclicWeilAdelicMap_finiteProjection (v : FinitePlace K) (w : FinitePlacesAbove L v)
    (g : AdelicGroupPoints K W) :
    FiniteAdelicGL.localProjection L n w.1 (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) =
      Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v w)
        (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K W (.inr v) g)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change adeleProjection L (.inr w.1) (cyclicWeilAdelicMap K L n g i j) =
    finiteWeilCoefficient K L v w
      (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K W (.inr v) g) i j)
  rw [cyclicWeilAdelicMap_entry, localPointsEquiv_entry, finiteWeilCoefficient_tensorProjection]

/-- The upper infinite projection of an adelic Weil point is the corresponding
completion coordinate of its local tensor matrix. -/
theorem cyclicWeilAdelicMap_infiniteProjection (v : InfinitePlace K) (w : InfinitePlacesAbove L v)
    (g : AdelicGroupPoints K W) :
    Matrix.GeneralLinearGroup.map (adeleProjection L (.inl w.1)).toRingHom
        (cyclicWeilAdelicMap K L n g) =
      Matrix.GeneralLinearGroup.map (infiniteWeilCoefficient K L v w)
        (localPointsEquiv K L n (.inl v) (AdelicGroupPoints.atPlace K W (.inl v) g)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change adeleProjection L (.inl w.1) (cyclicWeilAdelicMap K L n g i j) =
    infiniteWeilCoefficient K L v w
      (localPointsEquiv K L n (.inl v) (AdelicGroupPoints.atPlace K W (.inl v) g) i j)
  rw [cyclicWeilAdelicMap_entry, localPointsEquiv_entry, infiniteWeilCoefficient_tensorProjection]

/-- The prescribed finite-place integral subgroup is the intersection of the
integral matrix conditions at the actual upper places. -/
theorem cyclicWeilAdelicMap_mem_localIntegral_iff (v : FinitePlace K) (g : AdelicGroupPoints K W) :
    AdelicGroupPoints.atPlace K W (.inr v) g ∈ localIntegralFamily K L n (.inr v) ↔
      ∀ w : FinitePlacesAbove L v,
        FiniteAdelicGL.localProjection L n w.1 (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) ∈
          FiniteAdelicGL.localIntegral L n w.1 := by
  simp only [cyclicWeilAdelicMap_finiteProjection]
  exact mem_integralSubgroup_localIntegers_iff K L v n _

/-- The upper finite and infinite projections of an adelic Weil matrix agree with
its local completed tensor coordinates. At finite places they identify the
prescribed integral subgroups. -/
def WeilAdelicLocalCoordinatesStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (g : AdelicGroupPoints K (cyclicWeilGroup K L n)),
    (∀ (v : FinitePlace K) (w : FinitePlacesAbove L v),
      FiniteAdelicGL.localProjection L n w.1 (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) =
        Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v w)
          (localPointsEquiv K L n (.inr v) (AdelicGroupPoints.atPlace K (cyclicWeilGroup K L n) (.inr v) g))) ∧
    (∀ (v : InfinitePlace K) (w : InfinitePlacesAbove L v),
      Matrix.GeneralLinearGroup.map (adeleProjection L (.inl w.1)).toRingHom
          (cyclicWeilAdelicMap K L n g) =
        Matrix.GeneralLinearGroup.map (infiniteWeilCoefficient K L v w)
          (localPointsEquiv K L n (.inl v) (AdelicGroupPoints.atPlace K (cyclicWeilGroup K L n) (.inl v) g))) ∧
    (∀ v : FinitePlace K,
      AdelicGroupPoints.atPlace K (cyclicWeilGroup K L n) (.inr v) g ∈
        localIntegralFamily K L n (.inr v) ↔
        ∀ w : FinitePlacesAbove L v,
          FiniteAdelicGL.localProjection L n w.1 (AdelicGL.finite L n (cyclicWeilAdelicMap K L n g)) ∈
            FiniteAdelicGL.localIntegral L n w.1)

theorem weilAdelicLocalCoordinates : WeilAdelicLocalCoordinatesStatement.{u} := by
  intro K L _ _ _ _ _ _ n g
  exact ⟨fun v w => cyclicWeilAdelicMap_finiteProjection K L n v w g,
    fun v w => cyclicWeilAdelicMap_infiniteProjection K L n v w g,
    fun v => cyclicWeilAdelicMap_mem_localIntegral_iff K L n v g⟩

end Langlands.TraceFormula
