import Langlands.TraceFormula.GeneralLinearWeilAdelicTwistStatement
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.FiniteAdelicGL.LocalFactor
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicFunctoriality.IdeleNormLift
import Langlands.GroupScheme.IntegralModel.GeneralLinearStandardPoints

/-! # Coordinates of the Weil adelic comparison at upper places -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Langlands.Global.AdelicFunctoriality.InfiniteExtension
open Langlands Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

local instance (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance (F : Type u) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ'" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The canonical comparison used in the Weil twist and form-class statements, as a group map. -/
def weilGeneralLinearAdelicMap (n : ℕ) : AdelicGroupPoints K Wₙ →* AdelicGL L n :=
  (GeneralLinearGroupPoints.adelicHomeomorph L n).toMonoidHom.comp
    ((AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ) GLₙ'
      (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom).toMonoidHom.comp
      (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ).toMonoidHom)

/-- Every upper adelic matrix is the image of a Weil adelic point. -/
theorem weilGeneralLinearAdelicMap_surjective (n : ℕ) :
    Function.Surjective (weilGeneralLinearAdelicMap K L n) := by
  let e : AffineWeil.unitBaseChange K L GLₙ ≅ GLₙ' :=
    GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)
  have h : Function.Surjective
      (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ) GLₙ' e.hom) := by
    intro g
    refine ⟨AdelicGroupPoints.map L GLₙ' (AffineWeil.unitBaseChange K L GLₙ) e.inv g, ?_⟩
    rw [AdelicGroupAutomorphism.map_comp_apply, e.inv_hom_id, AdelicGroupAutomorphism.map_id_apply]
  exact (GeneralLinearGroupPoints.adelicHomeomorph L n).surjective.comp
    (h.comp (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ).surjective)

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
private theorem affineMatrix_baseChange (n : ℕ) (A : Type u) [CommRing A]
    [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    (x : (GLₙ).affinePoints (CommAlgCat.of K A)) :
    GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L) (CommAlgCat.of L A)
        ((AffineWeil.unitBaseChange K L GLₙ).affinePointsTarget
          (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom _
          (affinePointsBaseChangeMulEquiv K L A GLₙ x)) =
      GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) (CommAlgCat.of K A) x := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [GroupScheme.GeneralLinear.affinePointsEquiv_entry_evaluation,
    GroupScheme.GeneralLinear.affinePointsEquiv_entry_evaluation]
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (((affinePointsBaseChangeMulEquiv K L A GLₙ x) ≫
        (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom.hom.hom).left.appTop
          (GroupScheme.GeneralLinear.entrySection (Fin n) (CommRingCat.of L) i j)) =
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (x.left.appTop (GroupScheme.GeneralLinear.entrySection (Fin n) (CommRingCat.of K) i j))
  rw [GroupScheme.GeneralLinear.baseChangeIso_hom_entry,
    affinePointsBaseChangeMulEquiv_eq_ringPoint,
    Langlands.AlgebraicGeometry.PointTopology.ringPointBaseChangeEquiv_left_fst]
  rfl

private theorem adelicMap_eq_map_tensor (n : ℕ) (x : AdelicGroupPoints K Wₙ) :
    weilGeneralLinearAdelicMap K L n x =
      Matrix.GeneralLinearGroup.map (numberFieldAdeleTensorMap K L).toRingHom
        (GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
          (CommAlgCat.of K (L ⊗[K] Adeles K))
          (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K (Adeles K)) x)) := by
  change GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L)
      (CommAlgCat.of L (Adeles L))
      ((AffineWeil.unitBaseChange K L GLₙ).affinePointsTarget
        (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom _
        (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ x)) = _
  let : Algebra K (Adeles L) := ((algebraMap L (Adeles L)).comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L (Adeles L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [AdelicGaloisUnit.weilAdelicEquiv_eq, AdelicGaloisUnit.tensorAdelicEquiv_apply,
    affinePointsBaseChangeMulEquiv_naturality, affineMatrix_baseChange]
  exact GroupScheme.GeneralLinear.affinePointsEquiv_naturality _ _

omit [NumberField L] in
private theorem groundPoints_atPlace (n : ℕ) (i : Place K) (x : AdelicGroupPoints K Wₙ) :
    AffineWeil.unitGroundPointsEquiv K L GLₙ (placeCompletion K i) (atPlace K Wₙ i x) =
      (GLₙ).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)).restrictScalars K))
        (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K (Adeles K)) x) := by
  apply (affinePointsBaseChangeMulEquiv K L (L ⊗[K] placeCompletion K i) GLₙ).injective
  rw [← affinePointsBaseChangeMulEquiv_naturality]
  change (affinePointsBaseChangeMulEquiv K L (L ⊗[K] placeCompletion K i) GLₙ)
      ((affinePointsBaseChangeMulEquiv K L (L ⊗[K] placeCompletion K i) GLₙ).symm _) =
    (AffineWeil.unitBaseChange K L GLₙ).affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)))
      ((affinePointsBaseChangeMulEquiv K L (L ⊗[K] Adeles K) GLₙ)
        ((affinePointsBaseChangeMulEquiv K L (L ⊗[K] Adeles K) GLₙ).symm _))
  simp only [MulEquiv.apply_symm_apply]
  exact AffineWeil.pointsEquiv_naturality K L (AffineWeil.unitBaseChange K L GLₙ)
    (adeleProjection K i) x

private theorem adelicMap_local_of_factor (n : ℕ) (i : Place K) (j : Place L)
    (a : LocalBaseChangeAlgebra K L i →+* placeCompletion L j)
    (ha : ∀ z : L ⊗[K] Adeles K, adeleProjection L j (numberFieldAdeleTensorMap K L z) =
      a (localSwap K L i (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i) z)))
    (x : AdelicGroupPoints K Wₙ) :
    Matrix.GeneralLinearGroup.map (adeleProjection L j).toRingHom
        (weilGeneralLinearAdelicMap K L n x) =
      Matrix.GeneralLinearGroup.map a (localPointsEquiv K L n i (atPlace K Wₙ i x)) := by
  rw [adelicMap_eq_map_tensor]
  simp only [localPointsEquiv, MulEquiv.trans_apply, groundPoints_atPlace]
  have hn := GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin n)
    (CommAlgCat.ofHom
      ((Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)).restrictScalars K))
    (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K (Adeles K)) x)
  rw [show GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) _
      ((GLₙ).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)).restrictScalars K))
        (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K (Adeles K)) x)) = _ from hn]
  apply Units.ext
  apply Matrix.ext
  intro b c
  exact ha _

/-- At a finite upper place `w` over `v`, the adelic comparison is the `w` component
of the completed tensor comparison applied to the point at `v`. -/
theorem weilGeneralLinearAdelicMap_finite (n : ℕ) (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v) (x : AdelicGroupPoints K Wₙ) :
    FiniteAdelicGL.localProjection L n w.1 (AdelicGL.finite L n (weilGeneralLinearAdelicMap K L n x)) =
      Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
          (finiteTensorMap v).toRingHom)
        (localPointsEquiv K L n (.inr v) (atPlace K Wₙ (.inr v) x)) := by
  apply adelicMap_local_of_factor K L n (.inr v) (.inr w.1)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [adeleProjection_inr, numberFieldAdeleTensorMap_tmul_finite]
    change algebraMap L (w.1.adicCompletion L) a *
      FiniteExtension.completionMap (w.1.under (𝓞 K)) w.1 (b.2 (w.1.under (𝓞 K))) =
        finiteTensorMap v ((b.2 v) ⊗ₜ[K] a) w
    rw [finiteTensorMap_tmul, completionMap_under_eq v w.1 b.2, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- At an infinite upper place the adelic comparison factors through the lower completion. -/
private theorem weilGeneralLinearAdelicMap_infinite (n : ℕ) (w : NumberField.InfinitePlace L)
    (x : AdelicGroupPoints K Wₙ) :
    let v := w.comap (algebraMap K L)
    let q : InfinitePlacesAbove L v := ⟨w, ⟨rfl⟩⟩
    Matrix.GeneralLinearGroup.map (adeleProjection L (.inl w)).toRingHom
      (weilGeneralLinearAdelicMap K L n x) = Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun j : InfinitePlacesAbove L v => j.1.Completion) q).comp
          (infiniteTensorMap v).toRingHom)
        (localPointsEquiv K L n (.inl v) (atPlace K Wₙ (.inl v) x)) := by
  dsimp only
  apply adelicMap_local_of_factor K L n (.inl (w.comap (algebraMap K L))) (.inl w)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [adeleProjection_inl, numberFieldAdeleTensorMap_tmul_infinite]
    change algebraMap L w.Completion a * infiniteCompletionMap (algebraMap K L) w
        (b.1 (w.comap (algebraMap K L))) =
      infiniteTensorMap (w.comap (algebraMap K L)) ((b.1 (w.comap (algebraMap K L))) ⊗ₜ[K] a)
        (⟨w, ⟨rfl⟩⟩ : InfinitePlacesAbove L (w.comap (algebraMap K L)))
    rw [infiniteTensorMap_tmul, mul_comm]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
/-- A finite local insertion below has identity archimedean component above. -/
theorem weilGeneralLinearAdelicMap_ofPlace_infinite (n : ℕ) (v : Langlands.Global.FinitePlace K)
    (y : PlaceGroupPoints K Wₙ (.inr v)) :
    AdelicGL.infinite L n (weilGeneralLinearAdelicMap K L n (ofPlace K Wₙ (.inr v) y)) = 1 := by
  rw [← (AdelicGL.infinite L n).map_one]
  apply Units.ext
  apply Matrix.ext
  intro a b
  funext w
  have hw := weilGeneralLinearAdelicMap_infinite K L n w (ofPlace K Wₙ (.inr v) y)
  dsimp only at hw
  have h1 := atPlace_ofPlace_of_ne K Wₙ (.inr v) (.inl (w.comap (algebraMap K L))) (by simp) y
  rw [h1, map_one, map_one] at hw
  rw [← (Matrix.GeneralLinearGroup.map (adeleProjection L (.inl w)).toRingHom).map_one] at hw
  exact congrArg (fun g : GeneralLinear n w.Completion => g a b) hw

/-- Above a finite place other than the insertion place, the matrix component is the identity. -/
theorem weilGeneralLinearAdelicMap_ofPlace_finite_of_ne (n : ℕ)
    (v : Langlands.Global.FinitePlace K) (w : Langlands.Global.FinitePlace L)
    (h : w.under (𝓞 K) ≠ v) (y : PlaceGroupPoints K Wₙ (.inr v)) :
    FiniteAdelicGL.localProjection L n w
      (AdelicGL.finite L n (weilGeneralLinearAdelicMap K L n (ofPlace K Wₙ (.inr v) y))) = 1 := by
  rw [weilGeneralLinearAdelicMap_finite K L n (w.under (𝓞 K)) ⟨w, liesOver_under w⟩,
    atPlace_ofPlace_of_ne K Wₙ (.inr v) (.inr _) (Sum.inr_injective.ne h),
    (localPointsEquiv K L n (.inr _)).map_one, map_one]

/-- The comparison sends a finite local insertion to the finite adelic subgroup upstairs. -/
theorem weilGeneralLinearAdelicMap_ofPlace_ofFinite (n : ℕ) (v : Langlands.Global.FinitePlace K)
    (y : PlaceGroupPoints K Wₙ (.inr v)) :
    AdelicGL.ofFinite L n (AdelicGL.finite L n (weilGeneralLinearAdelicMap K L n
      (ofPlace K Wₙ (.inr v) y))) =
      weilGeneralLinearAdelicMap K L n (ofPlace K Wₙ (.inr v) y) := by
  let z := weilGeneralLinearAdelicMap K L n (ofPlace K Wₙ (.inr v) y)
  change AdelicGL.pair L n 1 (AdelicGL.finite L n z) = z
  rw [← weilGeneralLinearAdelicMap_ofPlace_infinite K L n v y]
  exact AdelicGL.pair_projections L n z

end Langlands.TraceFormula
