import Langlands.Stabilization.TwistedElliptic.ApproximationLevel
import Langlands.Stabilization.TwistedElliptic.AdelicToralNeutralization
import Langlands.Stabilization.Elliptic.AdelicTorusScalars

/-! # Evaluation at all conjugate local projections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Neutralization

open Global GroupScheme Elliptic.AdelicLocalization Adelic
open Approximation (Level res lc onto)
open scoped Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]

variable (p : Pl F)

def place (g : Gal F) : GeomAdeles F →ₐ[F] Ω F p :=
  Algebra.TensorProduct.lift ((emb F p).comp g.toAlgHom)
    ((IsScalarTower.toAlgHom F (K F p) (Ω F p)).comp (project F p)) (fun _ _ => Commute.all _ _)

theorem place_tmul (g : Gal F) (x : AlgebraicClosure F) (y : 𝔸[F]) :
    place p g (x ⊗ₜ[F] y) =
      emb F p (g x) * algebraMap (K F p) (Ω F p) (project F p y) := rfl

theorem place_level (E : Level F) (g : Gal F) :
    (place p g).comp (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField) = atPlace F E p (res E g) := by
  apply Algebra.TensorProduct.ext'
  intro x y
  change emb F p (g (algebraMap E _ x)) * _ =
    emb F p (algebraMap E _ (g.restrictNormal E x)) * _
  rw [AlgEquiv.restrictNormal_commutes]
  rfl

theorem place_act (τ : Γ F p) (g : Gal F) :
    (τ.restrictScalars F).toAlgHom.comp (place p g) = place p (down F p τ * g) := by
  apply Algebra.TensorProduct.ext'
  intro x y
  change τ (place p g (x ⊗ₜ[F] y)) = place p _ _
  rw [place_tmul, place_tmul, map_mul, τ.commutes, AlgEquiv.mul_apply]
  exact congrArg (· * _) (Galois.decompositionMonoidHom_apply _ _ _).symm

theorem place_ext {x y : GeomAdeles F} (h : ∀ p g, place p g x = place p g y) : x = y := by
  obtain ⟨L,hfin,hgal,hL⟩ := Elliptic.exists_finiteGalois_subset_range {x,y} (by simp)
  let E : Level F := .mk L
  obtain ⟨a, rfl⟩ := hL x (by simp)
  obtain ⟨b, rfl⟩ := hL y (by simp)
  apply congrArg
  let : NumberField E := NumberField.of_module_finite F E
  apply atPlace_ext F E
  intro p g
  obtain ⟨σ, rfl⟩ := onto E g
  rw [← place_level, AlgHom.comp_apply, AlgHom.comp_apply]
  exact h p σ

variable (C : GroupScheme (Spec (CommRingCat.of F)))

abbrev At := Lie.AffinePoints C (Ω F p)

scoped instance : MulDistribMulAction (Γ F p) (At p C) :=
  letI : MulDistribMulAction (Ω F p ≃ₐ[F] Ω F p) (At p C) :=
    GaloisPoint.coefficientAction F (Ω F p) C
  MulDistribMulAction.compHom _ (AlgEquiv.restrictScalarsHom F)

def ev (g : Gal F) : WidePoints C →* At p C := Lie.affineMap C (place p g)

theorem ev_action (g h : Gal F) (x : WidePoints C) :
    ev p C g (Adelic.action C h x) = ev p C (g * h) x := by
  have he : (place p g).comp (sigma h) = place p (g * h) :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  exact (Lie.affineMap_comp C (sigma h) (place p g) x).symm.trans
    (congrArg (fun u => Lie.affineMap C u x) he)

theorem ev_act (τ : Γ F p) (g : Gal F) (x : WidePoints C) :
    τ • ev p C g x = ev p C (down F p τ * g) x :=
  (Lie.affineMap_comp C (place p g) (τ.restrictScalars F).toAlgHom x).symm.trans
    (congrArg (fun u => Lie.affineMap C u x) (place_act p τ g))

theorem ev_level (E : Level F) (g : Gal F) (x : Lie.AffinePoints C (E ⊗[F] 𝔸[F])) :
    ev p C g (Lie.affineMap C (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField) x) =
      Lie.affineMap C (atPlace F E p (res E g)) x := by
  unfold ev
  rw [← Lie.affineMap_comp, place_level]

theorem ev_lc [IsAffine C.X.left] [LocallyOfFiniteType C.X.hom] (x : WidePoints C) :
    IsLocallyConstant fun g => ev p C g x := by
  obtain ⟨L,hfin,hgal,y,rfl⟩ := Elliptic.exists_levelMap_eq C x
  let E : Level F := .mk L
  have h : (fun g => ev p C g (Lie.affineMap C (Elliptic.levelMap L) y)) =
      fun g => Lie.affineMap C (atPlace F E p (res E g)) y := funext fun g => ev_level p C E g y
  rw [h]
  exact (lc E).comp (fun g => Lie.affineMap C (atPlace F E p g) y)

variable {C} {H : GroupScheme (Spec (CommRingCat.of F))}

def atMap (f : C ⟶ H) : At p C →* At p H :=
  C.affinePointsTarget f (CommAlgCat.of F (Ω F p))

theorem ev_map (f : C ⟶ H) (g : Gal F) (x : WidePoints C) :
    ev p H g (wideMap f x) = atMap p f (ev p C g x) :=
  (Category.assoc _ x f.hom.hom).symm

theorem atMap_act (f : C ⟶ H) (τ : Γ F p) (x : At p C) :
    τ • atMap p f x = atMap p f (τ • x) := (Category.assoc _ x f.hom.hom).symm

theorem ev_of_infinity (v : NumberField.InfinitePlace F) {x y : WidePoints C}
    (he : atInfinity C v x = atInfinity C v y) (g : Gal F) :
    ev (.inr v) C g x = ev (.inr v) C g y := by
  let p : Pl F := .inr v
  let f : AlgebraicClosure F ⊗[F] K F p →ₐ[F] Ω F p :=
    Algebra.TensorProduct.lift ((emb F p).comp g.toAlgHom)
      (IsScalarTower.toAlgHom F (K F p) (Ω F p)) (fun _ _ => Commute.all _ _)
  have h : f.comp ((infiniteProjection v).restrictScalars F) = place p g :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  change ev p C g x = ev p C g y
  unfold ev
  rw [← h, Lie.affineMap_comp, Lie.affineMap_comp]
  exact congrArg (Lie.affineMap C f) he

theorem infinite_eq {x y : GeomAdeles F}
    (h : ∀ (w : NumberField.InfinitePlace F) g, place (.inr w) g x = place (.inr w) g y)
    (v : NumberField.InfinitePlace F) : infiniteProjection v x = infiniteProjection v y := by
  let e : GeomAdeles F := (1 : AlgebraicClosure F) ⊗ₜ[F] ((1,0) : 𝔸[F])
  have hm : x * e = y * e := by
    apply place_ext
    rintro (w|w) g
    · have h0 : project F (.inl w) (1,0) = 0 := rfl
      rw [map_mul, map_mul, show place (.inl w) g e = 0 by
        unfold e; rw [place_tmul, h0, map_zero, mul_zero], mul_zero, mul_zero]
    · rw [map_mul, map_mul, h]
  have hp : infiniteProjection v e = 1 := rfl
  simpa only [map_mul, hp, mul_one] using congrArg (infiniteProjection v) hm

variable [IsAffineHom C.X.hom]

theorem ev_ext {x y : WidePoints C} (h : ∀ p g, ev p C g x = ev p C g y) : x = y := by
  apply (Lie.pointCoordinates C).injective
  apply AlgHom.ext
  intro c
  apply place_ext
  intro p g
  have he := congrArg (Lie.pointCoordinates C) (h p g)
  unfold ev at he
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at he
  exact DFunLike.congr_fun he c

theorem infinity_of_ev {x y : WidePoints C}
    (h : ∀ (w : NumberField.InfinitePlace F) g, ev (.inr w) C g x = ev (.inr w) C g y)
    (v : NumberField.InfinitePlace F) : atInfinity C v x = atInfinity C v y := by
  apply (Lie.pointCoordinates C).injective
  unfold atInfinity
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality]
  apply AlgHom.ext
  intro c
  apply infinite_eq _ v
  intro w g
  have he := congrArg (Lie.pointCoordinates C) (h w g)
  unfold ev at he
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at he
  exact DFunLike.congr_fun he c

end Langlands.Stabilization.TwistedElliptic.Neutralization
