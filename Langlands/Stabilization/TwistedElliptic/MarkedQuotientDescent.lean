import Langlands.Stabilization.TwistedElliptic.MarkedAmbientFrame
import Langlands.GroupScheme.Descent.GaloisHom

/-! # Descent of a comparison of quotient tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus FixedTate

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}
  {U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

theorem conjugate_fixed [NumberField F] (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp)
    (d : geometric U ≅ geometric V) (hd : ∀ (σ : Gal F) a, points d (σ • a) = σ • points d a)
    (σ : Gal F) : conjugate σ d.hom = d.hom := by
  apply WeylPoints.hom_ext_atGeom
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hU)
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hV)
  intro x
  obtain ⟨x,rfl⟩ := MulAction.surjective σ x
  rw [conjugate_at]
  exact (hd σ x).symm

theorem conjHom_eq (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : (bc).obj G ⟶ (bc).obj H) :
    FixedTate.conjHom σ f = descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) f := by
  apply Grp.hom_ext
  apply descentPoint_injective (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) H _
  simpa only [Category.id_comp] using
    (conjHom_point σ f _ (𝟙 _)).trans
      (descentPoint_comp_descentConjugate (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) f _ (𝟙 _)).symm

theorem invariant_iso [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (e : (bc).obj G ≅ (bc).obj H) (he : ∀ σ : Gal F, FixedTate.conjHom σ e.hom = e.hom) :
    ∃ f : G ≅ H, (bc).map f.hom = e.hom := by
  have hc (σ : Gal F) := (descentConjugate_eq_iff _ _ _ e.hom).mp
    ((conjHom_eq σ e.hom).symm.trans (he σ))
  exact ⟨Descent.GaloisHom.iso e.hom hc,Descent.GaloisHom.baseChange_iso_hom e.hom hc⟩

theorem descent_iso [NumberField F] (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp)
    (d : geometric U ≅ geometric V) (hd : ∀ (σ : Gal F) a, points d (σ • a) = σ • points d a) :
    ∃ f : U.toGrp ≅ V.toGrp, (bc).map f.hom = CommGroupScheme.groupHom d.hom := by
  have := hU.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hV.isConnectedReductive_of_fieldSplitting.isAffineHom
  exact invariant_iso (CommGroupScheme.groupIso d)
    (fun σ => congrArg CommGroupScheme.groupHom (conjugate_fixed hU hV d hd σ))

theorem carries_discrepancy (hT : T.Geometric) (hS : S.Geometric) (x : Geom L.group)
    (w : T.Target ≃* S.Target) (hc : T.Carries S x⁻¹ w) (σ : Gal F) (r : MulAut S.Target)
    (hr : S.Carries S (x⁻¹ * σ • x) r) (a : T.Target) : r (σ • w a) = w (σ • a) := by
  obtain ⟨b,rfl⟩ := hT.2.2.2.2.1 a
  obtain ⟨c,hc',_,hcq⟩ := hc.1 b
  obtain ⟨d,hd,_,hdq⟩ := hr.1 (σ • c)
  obtain ⟨e,he,_,heq⟩ := hc.1 (σ • b)
  have eq : d = e := by
    apply hS.1
    rw [inv_inv] at hc' he
    rw [← hd, ← he, S.incl_smul, ← hc', T.incl_smul, smul_mul', smul_mul', smul_inv']
    group
  rw [hcq, ← S.conorm_smul, hdq, eq, ← T.conorm_smul, heq]

theorem comparison_iso [NumberField F] (hU : IsTorus U.toGrp) (hT : T.Geometric)
    (hS : S.Geometric) (u : geometric U ≅ geometric S.coinv) (x : Geom L.group)
    (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r ∧
      ∀ a, r (σ • points u a) = points u (σ • a))
    (e : geometric T.coinv ≅ geometric S.coinv) (hc : T.Carries S x⁻¹ (points e)) :
    ∃ f : T.coinv.toGrp ≅ U.toGrp,
      (bc).map f.hom ≫ CommGroupScheme.groupHom u.hom = CommGroupScheme.groupHom e.hom := by
  have he (a : T.Target) : points u (points (e ≪≫ u.symm) a) = points e a := by
    rw [points_apply, points_apply, ← at_comp, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, points_apply]
  have hd (σ : Gal F) (a : T.Target) :
      points (e ≪≫ u.symm) (σ • a) = σ • points (e ≪≫ u.symm) a := by
    obtain ⟨r,hr,hr'⟩ := hw σ
    apply (points u).injective
    rw [he, ← hr', he, carries_discrepancy hT hS x _ hc σ r hr]
  obtain ⟨f,hf⟩ := descent_iso T.torusCoinv hU _ hd
  refine ⟨f,?_⟩
  rw [hf, ← WeylComparison.groupHom_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Langlands.Stabilization.TwistedElliptic.MarkedIndex
