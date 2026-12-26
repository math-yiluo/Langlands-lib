import Langlands.Stabilization.TwistedElliptic.EndoscopicWeyl

/-! # Reflections of the quotient torus for the endoscopic roots -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]

namespace GeometricRoot

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

theorem atGeom_mul (f : geometric S ⟶ geometric S) (a b : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom f) (a * b) =
      atGeom (CommGroupScheme.groupHom f) a * atGeom (CommGroupScheme.groupHom f) b := by
  simp [atGeom, map_mul]

theorem atGeom_add (f g : geometric S ⟶ geometric S) (a : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (f + g)) a =
      atGeom (CommGroupScheme.groupHom f) a * atGeom (CommGroupScheme.groupHom g) a := by
  unfold atGeom
  rw [← map_mul]
  congr 1
  change _ ≫ (f.toMul * g.toMul).hom.hom = (_ ≫ f.toMul.hom.hom) * (_ ≫ g.toMul.hom.hom)
  simp [MonObj.comp_mul]

theorem atGeom_comp (f g : geometric S ⟶ geometric S) (a : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (f ≫ g)) a =
      atGeom (CommGroupScheme.groupHom g) (atGeom (CommGroupScheme.groupHom f) a) := by
  simp [atGeom]
  rfl

theorem atGeom_id (a : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (𝟙 (geometric S))) a = a := by
  change geomEquiv S.toGrp (rationalPoints.map (𝟙 _) ((geomEquiv S.toGrp).symm a)) = a
  rw [rationalPoints.map_apply]
  simp

/-- For a character `χ` and a cocharacter `λ` with `⟨χ, λ⟩ = 2`, the endomorphism
`1 - λ ∘ χ` is an involution. -/
theorem one_sub_comp_involutive (p : Ch S × Adelic.X S)
    (hp : latticePairing (geometric S) p.1 p.2 = 2) :
    (𝟙 (geometric S) - p.1 ≫ p.2) ≫ (𝟙 (geometric S) - p.1 ≫ p.2) = 𝟙 (geometric S) := by
  have h : p.2 ≫ p.1 = (2 : ℤ) • 𝟙 _ := by
    rw [← gmEndEquiv_symm_apply, ← hp, latticePairing_apply, AddEquiv.symm_apply_apply]
  have hff : (p.1 ≫ p.2) ≫ (p.1 ≫ p.2) = (2 : ℤ) • (p.1 ≫ p.2) := by
    rw [Category.assoc, ← Category.assoc p.2, h, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, hff]
  abel

/-- The reflection `a ↦ a / λ(χ(a))` of the geometric points. -/
def reflection (p : Ch S × Adelic.X S) (hp : latticePairing (geometric S) p.1 p.2 = 2) :
    MulAut (Geom S.toGrp) where
  toFun := atGeom (CommGroupScheme.groupHom (𝟙 (geometric S) - p.1 ≫ p.2))
  invFun := atGeom (CommGroupScheme.groupHom (𝟙 (geometric S) - p.1 ≫ p.2))
  left_inv a := by rw [← atGeom_comp, one_sub_comp_involutive p hp, atGeom_id]
  right_inv a := by rw [← atGeom_comp, one_sub_comp_involutive p hp, atGeom_id]
  map_mul' := atGeom_mul _

theorem reflection_apply (p : Ch S × Adelic.X S) (hp : latticePairing (geometric S) p.1 p.2 = 2)
    (a : Geom S.toGrp) :
    reflection p hp a = a / atGeom (CommGroupScheme.groupHom (p.1 ≫ p.2)) a := by
  apply eq_div_of_mul_eq'
  change atGeom (CommGroupScheme.groupHom (𝟙 (geometric S) - p.1 ≫ p.2)) a *
    atGeom (CommGroupScheme.groupHom (p.1 ≫ p.2)) a = a
  rw [← atGeom_add, sub_add_cancel, atGeom_id]

end GeometricRoot

namespace EndoscopicTorus

variable {L : QuasiSplitChart F} (T : EndoscopicTorus L)

theorem reflects_reflection (p : Ch T.coinv × Adelic.X T.coinv)
    (hp : latticePairing (geometric T.coinv) p.1 p.2 = 2) :
    T.Reflects p (GeometricRoot.reflection p hp) :=
  GeometricRoot.reflection_apply p hp

/-- Every endoscopic root pair has a reflection on the quotient torus. -/
theorem exists_reflects (hT : T.OrbitProperties) (κ : T.DualPoint) :
    ∀ p ∈ T.endoPairs κ, ∃ r, T.Reflects p r := by
  rintro p ⟨a, -, rfl⟩
  exact ⟨_, T.reflects_reflection a.endoPair (hT.2.2 a).2⟩

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic
