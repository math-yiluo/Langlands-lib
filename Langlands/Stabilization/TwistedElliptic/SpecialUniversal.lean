import Langlands.Global.AdelicGroupRationalTopology
import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosedProof
import Langlands.GroupScheme.Lie.AffineCoordinates

/-! # The universal geometric chart image of an adelic point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.SpecialSupport

open GroupScheme Global Adelic
universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

variable {F : Type u} [Field F] [NumberField F]

section Tensor

variable {E A : Type u} [Field E] [Algebra F E] [CommRing A] [Algebra F A]

variable {X : Type u} (f : X → (A →ₐ[F] 𝔸[F]))

/-- Evaluation on the right tensor factor. -/
def specialize (x : X) : E ⊗[F] A →ₐ[E] E ⊗[F] 𝔸[F] :=
  Algebra.TensorProduct.map (AlgHom.id E E) (f x)

end Tensor

section Coordinates

variable (G : GroupScheme (Spec (CommRingCat.of F)))

/-- The coefficient ring of the universal adelic point. -/
abbrev Coord := C(AdelicGroupPoints F G, 𝔸[F])

abbrev evalAdelic (x : AdelicGroupPoints F G) : Coord G →ₐ[F] 𝔸[F] :=
  ContinuousMap.evalAlgHom F _ x

theorem continuous_evalAdelic (a : Coord G) : Continuous fun x => evalAdelic G x a :=
  a.continuous

end Coordinates

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

local notation "K" => AlgebraicClosure F

section LiftPoint

variable (H : GroupScheme (Spec (CommRingCat.of F)))
  {A B : Type u} [CommRing A] [Algebra F A]
  [Algebra (AlgebraicClosure F) A] [IsScalarTower F (AlgebraicClosure F) A]
  [CommRing B] [Algebra F B] [Algebra (AlgebraicClosure F) B]
  [IsScalarTower F (AlgebraicClosure F) B]

/-- Regard a coefficient point as a point of the geometric base change. -/
abbrev liftPoint (A : Type u) [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A] :=
  (Lie.affineBaseChangeEquiv F K H A).symm

omit [NumberField F] in
theorem liftPoint_map (e : A →ₐ[K] B) (x : Lie.AffinePoints H A) :
    Lie.affineMap (overClosure H) e (liftPoint H A x) =
      liftPoint H B (Lie.affineMap H (e.restrictScalars F) x) := by
  apply (Lie.affineBaseChangeEquiv F K H B).injective
  rw [Lie.affineBaseChangeEquiv_naturality]
  simp only [liftPoint, MulEquiv.apply_symm_apply]

theorem liftPoint_diagonal (x : Geom H) :
    liftPoint H (GeomAdeles F) (diagonal H x) =
      Lie.affineMap (overClosure H) (Algebra.ofId K (GeomAdeles F)) (liftPoint H K x) := by
  rw [liftPoint_map]
  rfl

end LiftPoint

section Universal

variable [IsAffine G.X.left] (D : TwistedInnerForm θ L)

/-- The image of the universal adelic point in the geometric twisted chart. -/
def universalImage : Lie.AffinePoints (overClosure L.group) (K ⊗[F] Coord G) :=
  (liftPoint G (K ⊗[F] Coord G)
    (Lie.affineMap G Algebra.TensorProduct.includeRight (universalPoint G)) ≫ D.groupIso.hom.hom.hom) *
  Lie.affineMap (overClosure L.group) (Algebra.ofId K (K ⊗[F] Coord G))
    (liftPoint L.group K D.origin)

theorem specialize_image (x : AdelicGroupPoints F G) :
    Lie.affineMap (overClosure L.group) (specialize (E := K) (evalAdelic G) x) (universalImage D) =
      liftPoint L.group (GeomAdeles F) (D.phiAdelic x) := by
  let e := specialize (E := K) (evalAdelic G) x
  let p := Lie.affineMap G (Algebra.TensorProduct.includeRight : Coord G →ₐ[F] K ⊗[F] Coord G)
    (universalPoint G)
  have hp : Lie.affineMap G (e.restrictScalars F) p = extend G x := by
    dsimp only [p, e, specialize, evalAdelic]
    rw [← Lie.affineMap_comp, Algebra.TensorProduct.map_restrictScalars_comp_includeRight,
      Lie.affineMap_comp, universalPoint_specialize]
    rfl
  have he : Lie.affineMap (overClosure L.group) e
      (liftPoint G (K ⊗[F] Coord G) p ≫ D.groupIso.hom.hom.hom) =
      liftPoint G (GeomAdeles F) (extend G x) ≫ D.groupIso.hom.hom.hom := by
    rw [← hp, ← liftPoint_map]
    simp only [Lie.affineMap_apply, Category.assoc]
  rw [universalImage, map_mul, he, ← Lie.affineMap_comp, Algebra.comp_ofId,
    ← liftPoint_diagonal, TwistedInnerForm.phiAdelic]
  simp only [liftPoint, map_mul, MulEquiv.symm_apply_apply]

end Universal

end Langlands.Stabilization.TwistedElliptic.SpecialSupport
