import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationStatement
import Langlands.GroupScheme.AffineWeilUnit
import Langlands.GroupScheme.CorepresentedAffineComparison

/-!
# Localization of the adelic comparison for `Res_{L/K} GL_n`: proof

See `GeneralLinearWeilAdelicLocalizationProof.md`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism

local instance isAffineGL (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance smoothGL (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

namespace GeneralLinearWeilAdelicLocalization

/-- The entries of the matrix of an affine point of `GL_n` are the global sections of the
point at the coordinate functions. -/
theorem affinePointsEquiv_entry {R : CommRingCat.{u}} (n : ℕ) (A : CommAlgCat R)
    (x : (algSpec R).obj (op A) ⟶ (GeneralLinear.groupScheme (Fin n) R).X) (i j : Fin n) :
    GeneralLinear.affinePointsEquiv (Fin n) R A x i j =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        (x.left.appTop (GeneralLinear.entrySection (Fin n) R i j)) := by
  have h := congrArg (fun g : GL (Fin n) A => g i j)
    (Corepresented.map_affineSectionsIso_pointsEquiv (GeneralLinear.functor (Fin n) R)
      (GeneralLinear.corepresentableBy (Fin n) R) A x)
  change (Corepresented.affineSectionsIso A).hom.hom.toRingHom
    (GeneralLinear.pointsEquiv (Fin n) R _ x i j) =
      GeneralLinear.affinePointsEquiv (Fin n) R A x i j at h
  rw [← h, Corepresented.affineSectionsIso_hom_ringHom, GeneralLinear.pointsEquiv_apply_apply]
  rfl

/-- The base-change isomorphism evaluates each entry on the projected affine point. -/
theorem baseChange_affine_entry {R S : CommRingCat.{u}} (b : Spec S ⟶ Spec R)
    (n : ℕ) (A : CommAlgCat S)
    (x : (algSpec S).obj (op A) ⟶
      ((GroupScheme.baseChange b).obj (GeneralLinear.groupScheme (Fin n) R)).X) (i j : Fin n) :
    GeneralLinear.affinePointsEquiv (Fin n) S A
        (x ≫ (GeneralLinear.baseChangeIso (Fin n) b).hom.hom.hom) i j =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom
        ((x.left ≫ pullback.fst (GeneralLinear.groupScheme (Fin n) R).X.hom b).appTop
          (GeneralLinear.entrySection (Fin n) R i j)) := by
  rw [GeneralLinear.baseChangeIso, comp_isoOfPoints_hom]
  let T := (algSpec S).obj (op A)
  let y := GeneralLinear.baseChangeGLPointsEquiv (Fin n) b T x
  have h := congrArg (fun g : GL (Fin n) A => g i j)
    (Corepresented.map_affineSectionsIso_pointsEquiv (GeneralLinear.functor (Fin n) S)
      (GeneralLinear.corepresentableBy (Fin n) S) A y)
  change (Corepresented.affineSectionsIso A).hom.hom.toRingHom
    (GeneralLinear.pointsEquiv (Fin n) S T y i j) =
      GeneralLinear.affinePointsEquiv (Fin n) S A y i j at h
  rw [← h, Corepresented.affineSectionsIso_hom_ringHom]
  simp only [y, GeneralLinear.baseChangeGLPointsEquiv, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, GeneralLinear.pointsEquiv_apply_apply, baseChangePointsEquiv_left]
  rfl

/-- For an `L`-algebra `T`, the matrix over `T` of a `T`-point of `GL_n` over `K` is the matrix
of the corresponding point of the base change, read through the base-change isomorphism of
`GL_n`. -/
theorem affinePointsEquiv_baseChange (K L T : Type u) [Field K] [Field L] [CommRing T]
    [Algebra K L] [Algebra K T] [Algebra L T] [IsScalarTower K L T] (n : ℕ)
    (p : (GLₙ).affinePoints (CommAlgCat.of K T)) :
    GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L) (CommAlgCat.of L T)
        (affinePointsBaseChangeMulEquiv K L T GLₙ p ≫
          (GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom.hom.hom) =
      GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K) (CommAlgCat.of K T) p := by
  have h : (affinePointsBaseChangeMulEquiv K L T GLₙ p).left ≫
      pullback.fst (GLₙ).X.hom (Spec.algebraMap K L) = p.left := by
    have := affinePointsBaseChangeMulEquiv_symm_left K L T GLₙ
      (affinePointsBaseChangeMulEquiv K L T GLₙ p)
    rw [MulEquiv.symm_apply_apply] at this
    exact this.symm
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [baseChange_affine_entry, affinePointsEquiv_entry, h]
  rfl

/-- The comparison `W(A) ≃ GL_n(L ⊗_K A)` is natural in the `K`-algebra `A`. -/
theorem unitGroundPointsEquiv_naturality (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (n : ℕ)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (a : A →ₐ[K] B) (q : (Wₙ).affinePoints (CommAlgCat.of K A)) :
    AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K B)
        ((Wₙ).affinePointMap (CommAlgCat.ofHom a) q) =
      (GLₙ).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lTensor (S := L) L a).restrictScalars K))
        (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K A) q) := by
  let eB := affinePointsBaseChangeMulEquiv K L (L ⊗[K] B) GLₙ
  apply eB.injective
  have h := AffineWeil.pointsEquiv_naturality K L (AffineWeil.unitBaseChange K L GLₙ) a q
  change eB (eB.symm (AffineWeil.pointsEquiv K L (AffineWeil.unitBaseChange K L GLₙ)
    (CommAlgCat.of K B) ((Wₙ).affinePointMap (CommAlgCat.ofHom a) q))) = _
  rw [MulEquiv.apply_symm_apply]
  change _ = affinePointsBaseChangeMulEquiv K L (L ⊗[K] B) GLₙ _
  rw [← affinePointsBaseChangeMulEquiv_naturality]
  simpa only [AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    using h

end GeneralLinearWeilAdelicLocalization

open GeneralLinearWeilAdelicLocalization

set_option maxRecDepth 4000 in
/-- The local components of the adelic comparison `W(𝔸_K) ≃ GL_n(𝔸_L)` for
`W = Res_{L/K} GL_n` are the local comparisons `W(K_i) ≃ GL_n(K_i ⊗_K L)`. -/
theorem generalLinearWeilAdelicLocalization :
    GeneralLinearWeilAdelicLocalizationStatement.{u} := by
  intro K _ _ L _ _ _ _ n g i r
  let p := AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K (Adeles K)) g
  let M := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
    (CommAlgCat.of K (L ⊗[K] Adeles K)) p
  have hΦ : GeneralLinearGroupPoints.adelicHomeomorph L n
      (AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₙ)
        (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of L))
        (GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom
        (AdelicGaloisUnit.weilAdelicEquiv K L GLₙ g)) =
      Matrix.GeneralLinearGroup.map (numberFieldAdeleTensorMap K L).toRingHom M := by
    rw [AdelicGaloisUnit.weilAdelicEquiv_eq, AdelicGaloisUnit.tensorAdelicEquiv_apply]
    change GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of L)
      (CommAlgCat.of L (Adeles L))
      (((algSpec (CommRingCat.of L)).map (CommAlgCat.ofHom (numberFieldAdeleTensorMap K L)).op ≫
        affinePointsBaseChangeMulEquiv K L (L ⊗[K] Adeles K) GLₙ p) ≫
        (GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)).hom.hom.hom) = _
    rw [Category.assoc, GeneralLinear.affinePointsEquiv_naturality,
      affinePointsEquiv_baseChange]
    rfl
  have hloc : localPointsEquiv K L n i (atPlace K Wₙ i g) =
      Matrix.GeneralLinearGroup.map
        ((localSwap K L i).toRingHom.comp
          (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)).toRingHom) M := by
    have hn := unitGroundPointsEquiv_naturality K L n (adeleProjection K i) g
    change Units.mapEquiv (localSwap K L i).mapMatrix.toMulEquiv
      (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of K)
        (CommAlgCat.of K (L ⊗[K] placeCompletion K i))
        (AffineWeil.unitGroundPointsEquiv K L GLₙ (CommAlgCat.of K (placeCompletion K i))
          ((Wₙ).affinePointMap (CommAlgCat.ofHom (adeleProjection K i)) g))) = _
    rw [hn, GroupScheme.affinePointMap_apply, GeneralLinear.affinePointsEquiv_naturality]
    apply Units.ext
    apply Matrix.ext
    intro a b
    rfl
  rw [hΦ, hloc]
  apply Units.ext
  apply Matrix.ext
  intro a b
  change localSwap K L i (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i)
      ((numberFieldAdeleTensorEquiv K L).symm (numberFieldAdeleTensorEquiv K L (M a b)))) =
    localSwap K L i (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K i) (M a b))
  rw [AlgEquiv.symm_apply_apply]

end Langlands.TraceFormula
