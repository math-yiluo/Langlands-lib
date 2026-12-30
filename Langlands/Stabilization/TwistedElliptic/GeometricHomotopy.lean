import Langlands.Stabilization.TwistedElliptic.EndoscopicDisplacement
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.TwistedElliptic.InnerAction

/-! # From a homotopy of geometric maps to one on adelic classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment

open GroupScheme GaloisH1 Adelic GeometricEvaluation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
  {G G' I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ G'} {T : TorusResolution i} {R : TorusResolution j}
  {e : Geom G → Geom G'} {A A' : T.Alignment R e}

/-- The homotopy identities before passing to classes. The family `L` is
specified by its linear part, with the Galois action on the input. -/
structure GeometricHomotopy (B : A.Correction) (B' : A'.Correction) where
  H : overClosure T.Tsc.toGrp ⟶ overClosure R.Ssc.toGrp
  K : overClosure T.V.toGrp ⟶ overClosure R.Tsc.toGrp
  L : Gal F → (overClosure T.V.toGrp ⟶ overClosure R.Ssc.toGrp)
  lcL : IsLocallyConstant L
  eqA : ∀ x, geomIso A'.a x = geomIso A.a x * atGeom H (onPoints T.f x)
  eqB : ∀ x, geomIso A'.b x = geomIso A.b x * onPoints R.f (atGeom H x) *
    atGeom K (onPoints T.v (onPoints T.r x))
  eqC : ∀ x, geomIso A'.c x = geomIso A.c x * onPoints R.v (onPoints R.r (atGeom K x))
  eqU : ∀ σ x, atGeom (B'.Z σ) (onPoints T.r (σ • x)) =
    atGeom (B.Z σ) (onPoints T.r (σ • x)) * (σ • atGeom H x) / atGeom H (σ • x) *
      atGeom (L σ) (σ • onPoints T.v (onPoints T.r x))
  eqV : ∀ σ x, atGeom (B'.V σ) (σ • x) =
    atGeom (B.V σ) (σ • x) * (σ • atGeom K x) / atGeom K (σ • x) /
      onPoints R.f (atGeom (L σ) (σ • x))
  eqW : ∀ σ τ x, atGeom (B'.W σ τ) ((σ * τ) • x) =
    atGeom (B.W σ τ) ((σ * τ) • x) * atGeom (L (σ * τ)) ((σ * τ) • x) /
      ((σ • atGeom (L τ) (τ • x)) * atGeom (L σ) (σ • τ • x))

namespace GeometricHomotopy

variable {B : A.Correction} {B' : A'.Correction} (D : GeometricHomotopy B B')
  {φ φ' : T.tori.classes.Transport R.tori.classes}

private theorem wideA (x : WidePoints T.Ssc.toGrp) :
    atWide A'.a.hom x = atWide A.a.hom x * atWide D.H (wideMap T.f x) :=
  (Represents.iso A'.a).wide_eq
    ((Represents.iso A.a).mul ((Represents.hom D.H).comp (.base T.f)))
    T.maxSsc.1 (torus_geom R.maxSsc.1) D.eqA x

private theorem wideB (x : WidePoints T.Tsc.toGrp) :
    atWide A'.b.hom x = atWide A.b.hom x * wideMap R.f (atWide D.H x) *
      atWide D.K (wideMap (T.r ≫ T.v) x) := by
  rw [← wideMap_comp_apply]
  exact (Represents.iso A'.b).wide_eq
    (((Represents.iso A.b).mul ((Represents.base R.f).comp (.hom D.H))).mul
      ((Represents.hom D.K).comp ((Represents.base T.v).comp (.base T.r))))
    T.maxTsc.1 (torus_geom R.maxTsc.1) D.eqB x

private theorem wideC (x : WidePoints T.V.toGrp) :
    atWide A'.c.hom x = atWide A.c.hom x * wideMap (R.r ≫ R.v) (atWide D.K x) := by
  rw [← wideMap_comp_apply]
  exact (Represents.iso A'.c).wide_eq
    ((Represents.iso A.c).mul
      ((Represents.base R.v).comp ((Represents.base R.r).comp (.hom D.K))))
    T.torusV (torus_geom R.torusV) D.eqC x

private theorem wideU (σ : Gal F) (x : WidePoints T.Tsc.toGrp) :
    atWide (B'.Z σ) (wideMap T.r (action T.Tsc.toGrp σ x)) =
      atWide (B.Z σ) (wideMap T.r (action T.Tsc.toGrp σ x)) *
        action R.Ssc.toGrp σ (atWide D.H x) / atWide D.H (action T.Tsc.toGrp σ x) *
        atWide (D.L σ) (action T.V.toGrp σ (wideMap (T.r ≫ T.v) x)) := by
  have h := ((Represents.hom (B'.Z σ)).comp (.base T.r)).wide_eq
    (((((Represents.hom (B.Z σ)).comp (.base T.r)).mul (.conj σ D.H)).div (.hom D.H)).mul
      ((Represents.hom (D.L σ)).comp ((Represents.base T.v).comp (.base T.r))))
    T.maxTsc.1 (torus_geom R.maxSsc.1) (by
      intro z
      simpa only [← onPoints_smul, smul_inv_smul] using D.eqU σ (σ⁻¹ • z))
    (action T.Tsc.toGrp σ x)
  rw [act_cancel, wideMap_comp_apply, wideMap_action (T.r ≫ T.v)] at h
  exact h

private theorem wideV (σ : Gal F) (x : WidePoints T.V.toGrp) :
    atWide (B'.V σ) (action T.V.toGrp σ x) =
      atWide (B.V σ) (action T.V.toGrp σ x) * action R.Tsc.toGrp σ (atWide D.K x) /
        atWide D.K (action T.V.toGrp σ x) / wideMap R.f (atWide (D.L σ) (action T.V.toGrp σ x)) := by
  have h := (Represents.hom (B'.V σ)).wide_eq
    ((((Represents.hom (B.V σ)).mul (.conj σ D.K)).div (.hom D.K)).div
      ((Represents.base R.f).comp (.hom (D.L σ)))) T.torusV (torus_geom R.maxTsc.1) (by
      intro z
      simpa only [smul_inv_smul] using D.eqV σ (σ⁻¹ • z)) (action T.V.toGrp σ x)
  rw [act_cancel] at h
  exact h

private theorem wideW (σ τ : Gal F) (x : WidePoints T.V.toGrp) :
    atWide (B'.W σ τ) (action T.V.toGrp (σ * τ) x) =
      atWide (B.W σ τ) (action T.V.toGrp (σ * τ) x) *
        atWide (D.L (σ * τ)) (action T.V.toGrp (σ * τ) x) /
        (action R.Ssc.toGrp σ (atWide (D.L τ) (action T.V.toGrp τ x)) *
          atWide (D.L σ) (action T.V.toGrp σ (action T.V.toGrp τ x))) := by
  have h := (Represents.hom (B'.W σ τ)).wide_eq
    (((Represents.hom (B.W σ τ)).mul (.hom (D.L (σ * τ)))).div
      ((Represents.conj σ (D.L τ)).mul (.hom (D.L σ)))) T.torusV (torus_geom R.maxSsc.1) (by
      intro z
      simpa only [mul_inv_rev, mul_smul, smul_inv_smul] using D.eqW σ τ ((σ * τ)⁻¹ • z))
    (action T.V.toGrp (σ * τ) x)
  simpa only [act_mul, act_cancel] using h

private def mapClasses {S U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure S.toGrp ⟶ overClosure U.toGrp) : Classes S →* Classes U :=
  QuotientGroup.map _ _ (wideTransport f) (by
    rintro _ ⟨x, rfl⟩
    exact atWide_diagonal_mem f x)

private theorem proj_surjective (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    Function.Surjective (proj S) := QuotientGroup.mk'_surjective _

set_option maxHeartbeats 1100000 in
include D in
/-- Any two transports realizing the corrected alignments are homotopic on
adelic classes when the geometric homotopy identities hold. -/
theorem onClasses (h : A.Induces B φ) (h' : A'.Induces B' φ') : Nonempty (φ.Homotopy φ') := by
  refine ⟨⟨mapClasses D.H, mapClasses D.K,
    fun σ => (mapClasses (D.L σ)).comp (classAction T.V σ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    exact (D.lcL.prodMk (AdelicCoefficient.isLocallyConstant_classes T.V T.torusV z)).comp
      fun p => mapClasses p.1 p.2
  · intro z
    obtain ⟨x, rfl⟩ := proj_surjective T.Ssc z
    have he := congrArg (proj R.Ssc) (D.wideA x)
    rw [map_mul, ← h'.1, ← h.1] at he
    exact he
  · intro z
    obtain ⟨x, rfl⟩ := proj_surjective T.Tsc z
    have he := congrArg (proj R.Tsc) (D.wideB x)
    rw [map_mul, map_mul (proj R.Tsc), ← h'.2.1, ← h.2.1] at he
    exact he
  · intro z
    obtain ⟨x, rfl⟩ := proj_surjective T.V z
    have he := congrArg (proj R.V) (D.wideC x)
    rw [map_mul, ← h'.2.2.1, ← h.2.2.1] at he
    exact he
  · intro σ z
    obtain ⟨x, rfl⟩ := proj_surjective T.Tsc z
    have he := congrArg (proj R.Ssc) (D.wideU σ x)
    simp only [map_mul (proj R.Ssc), map_div (proj R.Ssc), ← h'.2.2.2.1, ← h.2.2.2.1] at he
    exact he
  · intro σ z
    obtain ⟨x, rfl⟩ := proj_surjective T.V z
    have he := congrArg (proj R.Tsc) (D.wideV σ x)
    simp only [map_mul (proj R.Tsc), map_div (proj R.Tsc), ← h'.2.2.2.2.1, ← h.2.2.2.2.1] at he
    exact he
  · intro σ τ z
    obtain ⟨x, rfl⟩ := proj_surjective T.V z
    have he := congrArg (proj R.Ssc) (D.wideW σ τ x)
    simp only [map_mul (proj R.Ssc), map_div (proj R.Ssc), ← h'.2.2.2.2.2, ← h.2.2.2.2.2] at he
    exact he

end GeometricHomotopy
end Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment
