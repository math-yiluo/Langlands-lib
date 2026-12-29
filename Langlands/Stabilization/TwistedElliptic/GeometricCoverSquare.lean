import Langlands.Stabilization.TwistedElliptic.CriterionHasseLift
import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Lifting a geometric comparison of pairs to both derived covers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {F : Type u} [Field F]
    {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {T : TorusResolution i} {R : TorusResolution j}
    {e : overClosure G ≅ overClosure H} {f : overClosure I ≅ overClosure J}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "K" => AlgebraicClosure F

/-- The two comparisons of simply connected groups over the closure and their three squares. -/
structure GeometricCovers (T : TorusResolution i) (R : TorusResolution j)
    (e : overClosure G ≅ overClosure H) (f : overClosure I ≅ overClosure J) where
  ambient : overClosure T.CG ≅ overClosure R.CG
  stable : overClosure T.CI ≅ overClosure R.CI
  squareG : ambient.hom ≫ (B).map (R.πG ≫ R.dG) = (B).map (T.πG ≫ T.dG) ≫ e.hom
  squareI : stable.hom ≫ (B).map (R.πI ≫ R.dI ≫ identityComponentι J) =
    (B).map (T.πI ≫ T.dI ≫ identityComponentι I) ≫ f.hom
  square : stable.hom ≫ (B).map R.lift = (B).map T.lift ≫ ambient.hom

namespace GeometricCovers

private theorem cancel {C X Y D : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ Y} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)
    (hx : IsConnectedReductive (overClosure X)) {a b : overClosure X ⟶ overClosure C}
    (h : a ≫ (B).map (π ≫ d) = b ≫ (B).map (π ≫ d)) : a = b := by
  have := hc.isConnectedReductive.isAffineHom
  have hd : IsDerivedSubgroup ((B).map d) := hc.isDerivedSubgroup.baseChange_algebra K
  have : Mono ((B).map d).hom.hom := hd.isRepresentedBy.1
  apply (hc.isSimplyConnectedCover.isCentralIsogeny.baseChange (toAlgebraicClosure F)).cancel_of_connectedReductive hx
  apply Grp.hom_ext
  apply (cancel_mono ((B).map d).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, Category.assoc, ← Functor.map_comp, h]

private theorem cancel_lift (R : TorusResolution j) {X : GroupScheme (Spec (CommRingCat.of F))}
    (hx : IsConnectedReductive (overClosure X)) {a b : overClosure X ⟶ overClosure R.CI}
    (h : a ≫ (B).map R.lift = b ≫ (B).map R.lift) : a = b := by
  apply cancel R.coverI hx
  have hm := (IdentityComponent.isClosedSubgroup_identityComponentι J).comp R.closed
  have : Mono ((B).map (identityComponentι J ≫ j)).hom.hom :=
    (hm.baseChange (toAlgebraicClosure F)).mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono ((B).map (identityComponentι J ≫ j)).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, Category.assoc, ← Functor.map_comp,
    Category.assoc R.πI, ← R.square, Functor.map_comp, ← Category.assoc, h,
    Category.assoc]

private theorem identity_square (f : overClosure I ≅ overClosure J) :
    ∃ g : overClosure (identityComponent I) ≅ overClosure (identityComponent J),
      g.hom ≫ (B).map (identityComponentι J) = (B).map (identityComponentι I) ≫ f.hom := by
  let φ := algebraMap F K
  refine ⟨IdentityComponent.baseChangeIso I φ ≪≫ IdentityComponent.mapIso f ≪≫
    (IdentityComponent.baseChangeIso J φ).symm, ?_⟩
  change _ ≫ (GroupScheme.baseChange (IdentityComponent.specMap φ)).map (identityComponentι J) = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, IdentityComponent.baseChangeIso_inv_comp,
    IdentityComponent.mapIso_hom_identityComponentι, IdentityComponent.baseChangeIso_hom_identityComponentι_assoc]
  rfl

/-- A square over the algebraic closure lifts to compatible isomorphisms of both covers. -/
theorem exists_of_square (T : TorusResolution i) (R : TorusResolution j)
    (h : f.hom ≫ (B).map j = (B).map i ≫ e.hom) : Nonempty (GeometricCovers T R e f) := by
  obtain ⟨g, hg⟩ := identity_square f
  obtain ⟨a, ha⟩ := HasseChart.lift_iso T.coverG R.coverG e
  obtain ⟨b, hb⟩ := HasseChart.lift_iso T.coverI R.coverI g
  have hs : b.hom ≫ (B).map (R.πI ≫ R.dI ≫ identityComponentι J) =
      (B).map (T.πI ≫ T.dI ≫ identityComponentι I) ≫ f.hom := by
    rw [← Category.assoc R.πI, ← Category.assoc T.πI, Functor.map_comp, Functor.map_comp _ (T.πI ≫ T.dI),
      ← Category.assoc, hb, Category.assoc, hg, Category.assoc]
  refine ⟨a, b, ha, hs, ?_⟩
  apply cancel R.coverG
    T.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.baseChange_toAlgebraicClosure
  have ht : T.lift ≫ T.πG ≫ T.dG = (T.πI ≫ T.dI ≫ identityComponentι I) ≫ i := by
    simp only [Category.assoc, T.square]
  have hr : R.lift ≫ R.πG ≫ R.dG = (R.πI ≫ R.dI ≫ identityComponentι J) ≫ j := by
    simp only [Category.assoc, R.square]
  rw [Category.assoc, Category.assoc, ha, ← Functor.map_comp, hr, Functor.map_comp,
    ← Category.assoc, hs, Category.assoc, h, ← Category.assoc, ← Functor.map_comp,
    ← ht, Functor.map_comp, Category.assoc]

variable (E : GeometricCovers T R e f)

theorem onT {t : overClosure T.T.toGrp ≅ overClosure R.T.toGrp}
    {b : overClosure T.Tsc.toGrp ≅ overClosure R.Tsc.toGrp}
    (ht : t.hom ≫ (B).map R.t = (B).map T.t ≫ e.hom)
    (hb : b.hom ≫ (B).map R.r = (B).map T.r ≫ t.hom) :
    b.hom ≫ (B).map R.tsc = (B).map T.tsc ≫ E.ambient.hom := by
  apply cancel R.coverG ((T.maxTsc.1.baseChange («K» := K)).isConnectedReductive_of_fieldSplitting)
  rw [Category.assoc, Category.assoc, E.squareG, ← Functor.map_comp, ← R.r_spec,
    Functor.map_comp, ← Category.assoc, hb, Category.assoc, ht, ← Category.assoc, ← Functor.map_comp,
    T.r_spec, Functor.map_comp, Category.assoc]

theorem onS {a : overClosure T.Ssc.toGrp ≅ overClosure R.Ssc.toGrp}
    {b : overClosure T.Tsc.toGrp ≅ overClosure R.Tsc.toGrp}
    (hb : b.hom ≫ (B).map R.tsc = (B).map T.tsc ≫ E.ambient.hom)
    (ha : a.hom ≫ (B).map R.f = (B).map T.f ≫ b.hom) :
    a.hom ≫ (B).map R.s = (B).map T.s ≫ E.stable.hom := by
  apply cancel_lift R ((T.maxSsc.1.baseChange («K» := K)).isConnectedReductive_of_fieldSplitting)
  rw [Category.assoc, Category.assoc, E.square, ← Functor.map_comp, ← R.f_spec,
    Functor.map_comp, ← Category.assoc, ha, Category.assoc, hb, ← Category.assoc, ← Functor.map_comp,
    T.f_spec, Functor.map_comp, Category.assoc]

end GeometricCovers

end Langlands.Stabilization.TwistedElliptic.TorusResolution
