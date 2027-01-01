import Langlands.Stabilization.TwistedElliptic.CorrectedMarkingTransport
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.AmbientCoverAlignment
import Langlands.Stabilization.TwistedElliptic.MarkedQuotientDescent
import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionProof
import Langlands.Stabilization.TwistedElliptic.CriterionHasseLift
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry

/-! # Descending the comparison of the ambient tori and their covers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Corrected

open GroupScheme Centralizer GaloisH1 GeometricRoot Adelic
open TorusResolution SpecialPrenormInner EndoscopicTorus WeylPoints
open FixedTate (at_comp at_base conjugate conjugate_at split)
open private range_eq_of_points from Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
open private transport_range transport_closed from Langlands.Stabilization.TwistedElliptic.AmbientCoverAlignment

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  {T : EndoscopicTorus L} {x : Geom L.group}

local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

/-- The equality on geometric points gives equality of the two smooth closed subgroups. -/
private theorem image_eq (e : overClosure G ≅ overClosure L.group)
    (hr : ∀ g, g ∈ T.incl.range ↔ ∃ s, geomIso e (onPoints R.t s) = g) :
    SubgroupFunctor.range ((bc).map R.t ≫ e.hom) = SubgroupFunctor.range ((bc).map T.R.t) := by
  have := R.maxT.1.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure.smooth
  have := T.R.maxT.1.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure.smooth
  apply range_eq_of_points ((R.maxT.2.1.baseChange _).comp_iso e) (T.R.maxT.2.1.baseChange _)
  intro w
  rw [mem_range_carrier_iff T.R.t, show onPoints T.R.t = T.incl from rfl, hr]
  have hev (s : Geom R.T.toGrp) : geomIso e (onPoints R.t s) = atGeom ((bc).map R.t ≫ e.hom) s := by
    rw [geomIso_eq_atGeom, onPoints_eq_atGeom, atGeom_comp']
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨geomEquiv R.T.toGrp a, by rw [hev, atGeom, MulEquiv.symm_apply_apply]; rfl⟩
  · rintro ⟨s, hs⟩
    rw [hev, atGeom, EmbeddingLike.apply_eq_iff_eq] at hs
    exact ⟨_, hs⟩

/-- The toral cochain centralizes the transported torus, so its restriction
of the geometric comparison descends to the base field. -/
theorem descend_torus (ha : ∀ σ, D.translatedCochain x σ ∈ T.incl.range)
    (hr : ∀ g, g ∈ T.incl.range ↔ ∃ s, geomIso (transport D x) (onPoints R.t s) = g) :
    ∃ f : R.T.toGrp ≅ T.R.T.toGrp,
      (bc).map f.hom ≫ (bc).map T.R.t = (bc).map R.t ≫ (transport D x).hom := by
  let e := transport D x
  have hi := (R.maxT.2.1.baseChange (toAlgebraicClosure F)).comp_iso e
  have hj := T.R.maxT.2.1.baseChange (toAlgebraicClosure F)
  have he := image_eq e hr
  let d : geometric R.T ≅ geometric T.R.T :=
    CommGroupScheme.isoOfGroupIso (hi.sourceIsoOfRangeEq hj he)
  have hd : CommGroupScheme.groupHom d.hom ≫ (bc).map T.R.t = (bc).map R.t ≫ e.hom :=
    hi.sourceIsoOfRangeEq_hom_comp hj he
  have heval (s : Geom R.T.toGrp) : T.incl (MarkedIndex.points d s) =
      geomIso (transport D x) (onPoints R.t s) := by
    unfold EndoscopicTorus.incl
    rw [MarkedIndex.points_apply, onPoints_eq_atGeom, ← atGeom_comp', hd, atGeom_comp',
      ← onPoints_eq_atGeom]
    rfl
  have hσ (σ : Gal F) (s : Geom R.T.toGrp) :
      MarkedIndex.points d (σ • s) = σ • MarkedIndex.points d s := by
    apply T.incl_injective
    rw [T.incl_smul, heval, onPoints_smul, geomIso_transport_smul, ← heval]
    simp only [← T.incl_smul]
    obtain ⟨t, ht⟩ := ha σ
    rw [← ht, ← map_mul, mul_comm t, map_mul, mul_inv_cancel_right]
  obtain ⟨f, hf⟩ := MarkedIndex.descent_iso R.maxT.1 T.R.maxT.1 d hσ
  exact ⟨f, by rw [hf, hd]⟩

/-- Restrict a lift of the ambient isomorphism to the full inverse images
of the tori in the simply connected derived covers. -/
private theorem geometric_cover {e : overClosure G ≅ overClosure L.group}
    {f : R.T.toGrp ≅ T.R.T.toGrp}
    (hf : (bc).map f.hom ≫ (bc).map T.R.t = (bc).map R.t ≫ e.hom) :
    ∃ b : overClosure R.Tsc.toGrp ≅ overClosure T.R.Tsc.toGrp,
      b.hom ≫ (bc).map T.R.r = (bc).map R.r ≫ (bc).map f.hom := by
  obtain ⟨a, ha⟩ := HasseChart.lift_iso R.coverG T.R.coverG e
  have hT := transport_range e ((bc).mapIso f) hf
  have hS : (SubgroupFunctor.range ((bc).map T.R.tsc)).comap a.hom =
      SubgroupFunctor.range ((bc).map R.tsc) := by
    rw [← SubgroupFunctor.range_baseChange, ← SubgroupFunctor.range_baseChange, T.R.preimage,
      R.preimage, SubgroupFunctor.comap_baseChange, SubgroupFunctor.comap_baseChange,
      ← SubgroupFunctor.comap_comp, ha, SubgroupFunctor.comap_comp,
      SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, hT]
  obtain ⟨b, hb⟩ := transport_closed a (R.maxTsc.2.1.baseChange _) (T.R.maxTsc.2.1.baseChange _) hS
  have : Mono ((bc).map T.R.t).hom.hom := (T.R.maxT.2.1.baseChange _).mono_overHom
  refine ⟨b, ?_⟩
  apply Grp.hom_ext
  apply (cancel_mono ((bc).map T.R.t).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, Category.assoc, hf,
    ← Functor.map_comp, T.R.r_spec, Functor.map_comp, ← Category.assoc, hb,
    Category.assoc, ha, ← Category.assoc, ← Functor.map_comp, ← R.r_spec, Functor.map_comp,
    Category.assoc]

/-- The cover map is determined by its composite with the projection,
so the rationality of the square forces its descent too. -/
theorem descend_cover {e : overClosure G ≅ overClosure L.group}
    {f : R.T.toGrp ≅ T.R.T.toGrp}
    (hf : (bc).map f.hom ≫ (bc).map T.R.t = (bc).map R.t ≫ e.hom) :
    ∃ g : R.Tsc.toGrp ≅ T.R.Tsc.toGrp, g.hom ≫ T.R.r = R.r ≫ f.hom := by
  obtain ⟨b, hb⟩ := geometric_cover hf
  let d : geometric R.Tsc ≅ geometric T.R.Tsc := CommGroupScheme.isoOfGroupIso b
  have hv (s : Geom R.Tsc.toGrp) : onPoints T.R.r (atGeom (CommGroupScheme.groupHom d.hom) s) =
      onPoints f.hom (onPoints R.r s) := by
    change onPoints T.R.r (atGeom b.hom s) = _
    simp only [onPoints_eq_atGeom, ← atGeom_comp', hb]
  have hd (σ : Gal F) : conjugate σ d.hom = d.hom := by
    apply WeylCorrection.cancel_cover T R.maxTsc.1
    apply hom_ext_atGeom (split R.maxTsc.1) (split T.R.maxT.1)
    intro s
    obtain ⟨s, rfl⟩ := MulAction.surjective σ s
    rw [at_comp, at_comp, at_base, at_base, conjugate_at, onPoints_smul, hv, hv,
      onPoints_smul, onPoints_smul]
  have := R.maxTsc.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := T.R.maxTsc.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨g, hg⟩ := MarkedIndex.invariant_iso b
    (fun σ => congrArg CommGroupScheme.groupHom (hd σ))
  refine ⟨g, ?_⟩
  let := GaloisCocharacterDescent.faithful_algebraPullback F (AlgebraicClosure F)
  apply (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map_injective
  change (bc).map (g.hom ≫ T.R.r) = (bc).map (R.r ≫ f.hom)
  rw [Functor.map_comp, Functor.map_comp, hg, hb]

end Langlands.Stabilization.TwistedElliptic.Corrected
