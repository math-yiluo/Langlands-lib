import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # Conjugated corrections on adelic classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom H} {A : R.Alignment S e} {B : A.Correction}
  {φ : R.tori.classes.Transport S.tori.classes}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

theorem atWide_proj_congr {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure T.toGrp ⟶ overClosure U.toGrp)
    {x y : WidePoints T.toGrp} (h : proj T x = proj T y) :
    proj U (atWide f x) = proj U (atWide f y) := by
  have hx := (QuotientGroup.eq_one_iff _).mp
    (show proj T (x / y) = 1 by rw [map_div, h, div_self'])
  obtain ⟨d, hd⟩ := hx
  apply div_eq_one.mp
  rw [← map_div]
  have hdiv : atWide f x / atWide f y = atWide f (x / y) := by
    simp only [atWide, map_div, GrpObj.div_comp]
  rw [hdiv, ← hd]
  exact (QuotientGroup.eq_one_iff _).mpr (atWide_diagonal_mem f d)

omit [NumberField F] in
theorem hom_ext_geom_torus {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    {f g : overClosure T.toGrp ⟶ overClosure U.toGrp}
    (h : ∀ x, atGeom f x = atGeom g x) : f = g := by
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : IsAffineHom U.toGrp.X.hom := hU.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsReduced (overClosure T.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure T.toGrp).X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  have hx := h (geomEquiv T.toGrp x)
  simp only [atGeom, MulEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hx
  exact hx

namespace Alignment

theorem cover_wide (A : R.Alignment S e) (x : WidePoints R.Tsc.toGrp) :
    atWide A.t.hom (wideMap R.r x) = wideMap S.r (atWide A.b.hom x) := by
  have h : (bc).map R.r ≫ A.t.hom = A.b.hom ≫ (bc).map S.r := by
    apply hom_ext_geom_torus R.maxTsc.1 S.maxT.1
    intro t
    rw [WeylPoints.atGeom_comp',
      WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom]
    exact (A.cover t).symm
  rw [← atWide_baseChange, ← atWide_comp, h, atWide_comp, atWide_baseChange]

private theorem g_wide (R : TorusResolution i) (x : WidePoints R.Tsc.toGrp) :
    wideMap R.v (wideMap R.r x) = wideMap (R.r ≫ R.v) x := by
  simp only [wideMap, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

namespace Induces

theorem twistT_proj (h : A.Induces B φ) (σ : Gal F) (x : WidePoints R.Tsc.toGrp) :
    proj S.T (atWide (B.twistT σ) (wideMap R.r (action R.Tsc.toGrp σ x))) =
      proj S.T (wideMap S.r (action S.Tsc.toGrp σ (atWide A.b.hom x))) := by
  have hb := φ.actB σ (proj R.Tsc x)
  change classAction S.Tsc σ (φ.b (proj R.Tsc x)) =
    φ.b (proj R.Tsc (action R.Tsc.toGrp σ x)) * S.tori.classes.f (φ.U σ (proj R.Tsc x)) *
      φ.V σ (proj R.V (wideMap (R.r ≫ R.v) x)) at hb
  rw [h.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1] at hb
  have he : action R.V.toGrp σ (wideMap (R.r ≫ R.v) x) =
      wideMap R.v (wideMap R.r (action R.Tsc.toGrp σ x)) := by
    rw [g_wide]
    exact (map_action (R.r ≫ R.v) σ x).symm
  rw [he, mul_assoc] at hb
  simp only [Correction.twistT, atWide_mul, atWide_comp, atWide_baseChange, cover_wide,
    ← map_mul]
  exact congrArg (classMap S.r) hb.symm

theorem twistC_proj (h : A.Induces B φ) (σ : Gal F) (x : WidePoints R.V.toGrp) :
    proj S.V (atWide (B.twistC σ) (action R.V.toGrp σ x)) =
      proj S.V (action S.V.toGrp σ (atWide A.c.hom x)) := by
  have hc := φ.actC σ (proj R.V x)
  change classAction S.V σ (φ.c (proj R.V x)) =
    φ.c (proj R.V (action R.V.toGrp σ x)) * S.tori.classes.g (φ.V σ (proj R.V x)) at hc
  rw [h.2.2.1, h.2.2.1, h.2.2.2.2.1] at hc
  simp only [Correction.twistC, atWide_mul, atWide_comp, atWide_baseChange, g_wide, map_mul]
  exact hc.symm

theorem twistV_proj (h : A.Induces B φ) (σ τ : Gal F) (x : WidePoints R.V.toGrp) :
    proj S.Tsc (atWide (B.twistV σ τ) (action R.V.toGrp (σ * τ) x)) =
      proj S.Tsc (action S.Tsc.toGrp σ (atWide (B.V τ) (action R.V.toGrp τ x))) := by
  have hv := φ.actV σ τ (proj R.V x)
  change classAction S.Tsc σ (φ.V τ (proj R.V x)) =
    S.tori.classes.f (φ.W σ τ (proj R.V x)) * φ.V (σ * τ) (proj R.V x) /
      φ.V σ (proj R.V (action R.V.toGrp τ x)) at hv
  simp only [h.2.2.2.2.1, h.2.2.2.2.2] at hv
  rw [show action R.V.toGrp σ (action R.V.toGrp τ x) = action R.V.toGrp (σ * τ) x by
    rw [map_mul]; rfl] at hv
  simp only [Correction.twistV, atWide_div, atWide_mul, atWide_comp, atWide_baseChange,
    map_div, map_mul (proj S.Tsc)]
  exact hv.symm

end Induces
end Alignment

end Langlands.Stabilization.TwistedElliptic.TorusResolution
