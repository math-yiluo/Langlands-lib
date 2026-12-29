import Langlands.Stabilization.TwistedElliptic.ToralCommutator
import Langlands.Stabilization.TwistedElliptic.CriterionHasseLift
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.TwistedElliptic.CorrectionClasses

/-! # Ambient alignment on geometric adelic points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Adelic InnerFormTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] {G H T : GroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

theorem atGeom_conj (h : overClosure T ⟶ overClosure G) (p : Geom G) (x : Geom T) :
    atGeom (h ≫ ((overClosure G).innerIso ((geomEquiv G).symm p)).hom) x =
      p * atGeom h x * p⁻¹ := by
  rw [WeylPoints.atGeom_comp']
  exact geomIso_innerIso p _

theorem atWide_conj [NumberField F] (h : overClosure T ⟶ overClosure G) (p : Geom G)
    (x : WidePoints T) :
    atWide (h ≫ ((overClosure G).innerIso ((geomEquiv G).symm p)).hom) x =
      diagonal G p * atWide h x * (diagonal G p)⁻¹ := by
  have hm : wideConst ((geomEquiv G).symm p) = diagonal G p := by
    rw [wideConst_eq_diagonal]
    exact congrArg (diagonal G) ((geomEquiv G).apply_symm_apply p)
  exact (wideTransport_comp_innerIso h ((geomEquiv G).symm p) x).trans (by rw [hm]; rfl)

theorem hom_ext_geom_reductive (hT : IsConnectedReductive T) (hG : IsConnectedReductive G)
    {f g : overClosure T ⟶ overClosure G} (h : ∀ t, atGeom f t = atGeom g t) : f = g := by
  have := hT.baseChange_toAlgebraicClosure.smooth
  have := hG.baseChange_toAlgebraicClosure.isAffineHom
  have : IsReduced (overClosure T).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure T).X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  have hx := h (geomEquiv T x)
  simp only [atGeom, MulEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hx
  exact hx

variable {I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ G} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom G} (A : R.Alignment S e)

/-- Both resolutions cover the same ambient derived group. -/
theorem exists_cover_map (R : TorusResolution i) (S : TorusResolution j) :
    ∃ c : R.CG ⟶ S.CG, c ≫ S.πG ≫ S.dG = R.πG ≫ R.dG := by
  have hG := R.coverG.isConnectedReductive
  have := hG.isAffineHom
  have := S.coverG.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  let b := R.πG ≫ R.coverG.isDerivedSubgroup.map S.coverG.isDerivedSubgroup (𝟙 G)
  refine ⟨SimplyConnectedHomLift.liftHom b S.πG
    S.coverG.isSimplyConnectedCover.isCentralIsogeny
    R.coverG.isSimplyConnectedCover.isSimplyConnected
    S.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    inferInstance, ?_⟩
  rw [← Category.assoc, SimplyConnectedHomLift.liftHom_comp]
  dsimp only [b]
  rw [Category.assoc, IsDerivedSubgroup.map_comp, Category.comp_id]

namespace Alignment

variable {p : Geom S.CG}
  (hp : ∀ x, onPoints S.t (geomIso A.t x) =
    onPoints (S.πG ≫ S.dG) p * onPoints R.t x * (onPoints (S.πG ≫ S.dG) p)⁻¹)

include hp in
theorem lifted_torus [NumberField F] (x : WidePoints R.T.toGrp) :
    wideMap S.t (atWide A.t.hom x) = diagonal G (onPoints (S.πG ≫ S.dG) p) *
      wideMap R.t x * (diagonal G (onPoints (S.πG ≫ S.dG) p))⁻¹ := by
  have he : A.t.hom ≫ (bc).map S.t = (bc).map R.t ≫ ((overClosure G).innerIso
      ((geomEquiv G).symm (onPoints (S.πG ≫ S.dG) p))).hom := by
    apply hom_ext_geom_reductive R.maxT.1.isConnectedReductive_of_fieldSplitting
      R.coverG.isConnectedReductive
    intro z
    rw [atGeom_conj, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom]
    exact hp z
  rw [← atWide_baseChange, ← atWide_comp, he, atWide_conj, atWide_baseChange]

include hp in
theorem lifted_cover_torus [NumberField F] {c : R.CG ⟶ S.CG}
    (hc : c ≫ S.πG ≫ S.dG = R.πG ≫ R.dG) (x : WidePoints R.Tsc.toGrp) :
    wideMap S.tsc (atWide A.b.hom x) = diagonal S.CG p * wideMap c (wideMap R.tsc x) *
      (diagonal S.CG p)⁻¹ := by
  let u := (bc).map R.tsc ≫ (bc).map c
  have he : A.b.hom ≫ (bc).map S.tsc = u ≫ ((overClosure S.CG).innerIso
      ((geomEquiv S.CG).symm p)).hom := by
    have := S.coverG.isConnectedReductive.isAffineHom
    have hd := S.coverG.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
    have : Mono ((bc).map S.dG).hom.hom := hd.isRepresentedBy.1
    have hq := S.coverG.isSimplyConnectedCover.isCentralIsogeny.baseChange (toAlgebraicClosure F)
    apply hq.cancel_of_connectedReductive
      R.maxTsc.1.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure
    apply Grp.hom_ext
    apply (cancel_mono ((bc).map S.dG).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc _ ((bc).map S.πG),
      Category.assoc _ ((bc).map S.πG), ← Functor.map_comp]
    apply congrArg (fun a : overClosure R.Tsc.toGrp ⟶ overClosure G => a.hom.hom)
    apply hom_ext_geom_reductive R.maxTsc.1.isConnectedReductive_of_fieldSplitting
      R.coverG.isConnectedReductive
    intro z
    simp only [u, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]
    change onPoints _ (onPoints _ (geomIso A.b z)) = onPoints _
      (geomIso ((overClosure S.CG).innerIso ((geomEquiv S.CG).symm p)) _)
    rw [geomIso_innerIso, map_mul, map_mul, map_inv, ← StableIndexCount.onPoints_comp S.tsc,
      ← S.r_spec, StableIndexCount.onPoints_comp, A.cover, hp,
      ← StableIndexCount.onPoints_comp c, hc, ← StableIndexCount.onPoints_comp R.tsc,
      ← R.r_spec, StableIndexCount.onPoints_comp R.r]
  rw [← atWide_baseChange, ← atWide_comp, he, atWide_conj]
  simp only [u, atWide_comp, atWide_baseChange]

theorem quotient_wide [NumberField F] (x : WidePoints R.T.toGrp) :
    wideMap S.v (atWide A.t.hom x) = atWide A.c.hom (wideMap R.v x) := by
  have h : A.t.hom ≫ (bc).map S.v = (bc).map R.v ≫ A.c.hom := by
    apply hom_ext_geom_torus R.maxT.1 S.torusV
    intro t
    rw [WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom]
    exact A.quotient t
  rw [← atWide_baseChange, ← atWide_comp, h, atWide_comp, atWide_baseChange]

end Alignment
end Langlands.Stabilization.TwistedElliptic.TorusResolution
