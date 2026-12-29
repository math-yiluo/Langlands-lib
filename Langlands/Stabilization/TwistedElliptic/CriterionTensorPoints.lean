import Langlands.Stabilization.TwistedElliptic.CriterionGaloisCover
import Langlands.GroupScheme.TensorGaloisPoint
import Langlands.AlgebraicGeometry.PointTopology.ProductRingPoints
import Langlands.GroupScheme.CocycleBaseChangeTriviality

/-! # Tensor-valued points on the pullback of a coefficient cover -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic.GaloisCover

open GroupScheme GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false

variable {k L K : Type u} [Field k] [Field L] [Algebra k L] [Field K] [Algebra k K]
  (A : Type u) [CommRing A] [Algebra k A] (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "b" => Spec.algebraMap k A
local notation:max "U" E:max => Functor.obj (Over.pullback b) (GaloisCocycle.cover k E)
local notation "H" => Grp.X (Functor.obj (GroupScheme.baseChange b) G)

variable (k L) in
/-- The tensor spectrum, identified over the ground field with the pullback cover. -/
def testIso : ringTest k (L ⊗[k] A) ≅ (Over.map b).obj (U L) :=
  Over.isoMk (pullbackSpecIso k L A).symm (by
    change (pullbackSpecIso k L A).inv ≫ pullback.snd _ _ ≫ b = _
    rw [pullbackSpecIso_inv_snd_assoc]
    exact Over.w (ringTestMap k (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A)))

variable (L) in
/-- Sections over the extended cover are tensor-valued points of the original group. -/
def points : (U L ⟶ H) ≃* Lie.AffinePoints G (L ⊗[k] A) :=
  (baseChangePointsEquiv b G (U L)).trans {
    toFun := fun x => (testIso k L A).hom ≫ x
    invFun := fun x => (testIso k L A).inv ≫ x
    left_inv := by intro x; simp
    right_inv := by intro x; simp
    map_mul' := fun _ _ => MonObj.comp_mul _ _ _ }

theorem testIso_natural (e : L →ₐ[k] K) :
    (testIso k K A).hom ≫ (Over.map b).map ((Over.pullback b).map (ringTestMap k e)) =
      ringTestMap k (Algebra.TensorProduct.map e (AlgHom.id k A)) ≫ (testIso k L A).hom := by
  ext1
  change (pullbackSpecIso k K A).inv ≫ ((Over.pullback b).map (ringTestMap k e)).left =
    (ringTestMap k _).left ≫ (pullbackSpecIso k L A).inv
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst, ringTestMap_left]
    erw [pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
  · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd,
      ringTestMap_left]
    erw [pullbackSpecIso_inv_snd, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    congr 1
    ext x
    simp

theorem points_natural (e : L →ₐ[k] K) (x : U L ⟶ H) :
    points K A G ((Over.pullback b).map (ringTestMap k e) ≫ x) =
      Lie.affineMap G (Algebra.TensorProduct.map e (AlgHom.id k A)) (points L A G x) := by
  simp only [points, MulEquiv.trans_apply, baseChangePointsEquiv_naturality]
  change (testIso k K A).hom ≫ (Over.map b).map ((Over.pullback b).map (ringTestMap k e)) ≫
      baseChangePointsEquiv b G (U L) x =
    ringTestMap k (Algebra.TensorProduct.map e (AlgHom.id k A)) ≫
      (testIso k L A).hom ≫ baseChangePointsEquiv b G (U L) x
  rw [← Category.assoc, testIso_natural, Category.assoc]

theorem points_translate (σ : L ≃ₐ[k] L) (x : U L ⟶ H) :
    points L A G (translate b σ ≫ x) =
      TensorGaloisPoint.conjugate k L A G σ (points L A G x) :=
  points_natural A G σ.toAlgHom x

theorem testIso_counit (x : GaloisCocycle.cover k K ⟶ GaloisCocycle.cover k L) :
    (testIso k K A).hom ≫ (Over.map b).map ((Over.pullback b).map x) ≫
      (Over.mapPullbackAdj b).counit.app (GaloisCocycle.cover k L) =
    ringTestMap k (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) ≫ x := by
  ext1
  change (pullbackSpecIso k K A).inv ≫ ((Over.pullback b).map x).left ≫
    pullback.fst _ _ = _ ≫ x.left
  simp only [Over.pullback_map_left, pullback.lift_fst]
  erw [pullbackSpecIso_inv_fst_assoc]
  rfl

/-- A cocycle defined over the ground field evaluates on two pulled back
sections by extending scalars in the first tensor factor. -/
theorem points_baseChange (ξ : Cocycle G (GaloisCocycle.cover k L))
    (x y : GaloisCocycle.cover k K ⟶ GaloisCocycle.cover k L) :
    points K A G ((ξ.baseChangePullback b).toFun
        ((Over.pullback b).map x) ((Over.pullback b).map y)) =
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)
        (ξ.toFun x y) := by
  change (testIso k K A).hom ≫ baseChangePointsEquiv b G (U K) _ =
    ringTestMap k (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) ≫ ξ.toFun x y
  rw [Cocycle.baseChangePullback, Cocycle.baseChange_toFun, ← ξ.naturality,
    testIso_counit, testIso_counit, ξ.naturality]

variable (m : (L ≃ₐ[k] L) → Lie.AffinePoints G (L ⊗[k] A))
  (hm : ∀ σ τ, m (σ * τ) = m σ * TensorGaloisPoint.conjugate k L A G σ (m τ))

include hm in
private theorem crossed (σ τ : L ≃ₐ[k] L) :
    (points L A G).symm (m (σ * τ)) =
      (points L A G).symm (m σ) * (translate b σ ≫ (points L A G).symm (m τ)) := by
  apply (points L A G).injective
  rw [map_mul, points_translate, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, hm]

variable [FiniteDimensional k L] [IsGalois k L]

/-- The scheme cocycle attached to a tensor-valued crossed cocycle. -/
def tensorCocycle : Cocycle ((GroupScheme.baseChange b).obj G) (U L) :=
  ofValues b (fun σ => (points L A G).symm (m σ)) (crossed A G m hm)

include hm in
theorem tensorCocycle_apply (e : L →ₐ[k] K) (σ : L ≃ₐ[k] L) :
    points K A G ((tensorCocycle A G m hm).toFun ((Over.pullback b).map (ringTestMap k e))
        ((Over.pullback b).map (ringTestMap k e) ≫ translate b σ)) =
      Lie.affineMap G (Algebra.TensorProduct.map e (AlgHom.id k A)) (m σ) := by
  rw [tensorCocycle, ofValues_apply, points_natural, MulEquiv.apply_symm_apply]

end Langlands.Stabilization.TwistedElliptic.Adelic.GaloisCover
