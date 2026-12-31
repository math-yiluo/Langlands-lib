import Langlands.Stabilization.TwistedElliptic.MarkingData
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.WeylComparisonProof
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Torus.MaximalDescent
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof

/-! # Conjugation and descent of a marked torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}
  {G : GroupScheme (Spec (CommRingCat.of F))} {U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

theorem map_pair (hG : IsConnectedReductive G) (i : U.toGrp ⟶ G) (j : V.toGrp ⟶ G)
    (e : geometric U ≅ geometric V) (g : overClosure G ≅ overClosure G)
    (h : (bc).map i ≫ g.hom = CommGroupScheme.groupHom e.hom ≫ (bc).map j)
    (p : Ch U × X U) (hp : p ∈ pairs hG i) :
    (e.inv ≫ p.1,p.2 ≫ e.hom) ∈ pairs hG j := by
  have := hG.isAffineHom
  have : IsAffineHom (overClosure G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (toAlgebraicClosure F))
    infer_instance
  obtain ⟨J,hJ,P,hP,a,rfl⟩ := hp
  exact ⟨J,hJ,torusTransportRootDatum e P,IsRootDatumOf.torusTransport e g h hP,a,rfl⟩

theorem pairs_iff (hG : IsConnectedReductive G) (i : U.toGrp ⟶ G) (j : V.toGrp ⟶ G)
    (e : geometric U ≅ geometric V) (g : overClosure G ≅ overClosure G)
    (h : (bc).map i ≫ g.hom = CommGroupScheme.groupHom e.hom ≫ (bc).map j)
    (p : Ch U × X U) : p ∈ pairs hG i ↔ (e.inv ≫ p.1,p.2 ≫ e.hom) ∈ pairs hG j := by
  refine ⟨map_pair hG i j e g h p,fun hp => ?_⟩
  have h' : (bc).map j ≫ g.inv = CommGroupScheme.groupHom e.inv ≫ (bc).map i := by
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, ← WeylComparison.groupHom_comp,
      Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  simpa using map_pair hG j i e.symm g.symm h' _ hp

abbrev inner {H : GroupScheme (Spec (CommRingCat.of F))} (x : Geom H) :=
  (overClosure H).innerIso ((geomEquiv H).symm x)

theorem inner_apply (x : Geom G) (z : Geom G) : atGeom (inner x).hom z = x * z * x⁻¹ := by
  rw [inner, WeylComparison.atGeom_innerIso, MulEquiv.apply_symm_apply]

theorem conjugate_preserved (x : Geom L.group) (hx : geomAut L.twist x = x)
    (P : L.PreservedPair 1) : ∃ Q : L.PreservedPair 1, SubgroupFunctor.range Q.t =
    SubgroupFunctor.range (P.t ≫ (inner x).hom) := by
  have hact : (L.actionAt 1).hom = L.twistClosure.hom := by
    rw [QuasiSplitChart.actionAt, Endoscopy.SimultaneousTransfer.adjointAt, map_one,
      Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  have hc : (inner x).hom ≫ (L.actionAt 1).hom = (L.actionAt 1).hom ≫ (inner x).hom := by
    have he : (geomEquiv L.group).symm x ≫ L.twistClosure.hom.hom.hom =
        (geomEquiv L.group).symm x := by
      apply (geomEquiv L.group).injective
      rw [MulEquiv.apply_symm_apply]
      exact hx
    rw [hact, inner, innerIso_hom_comp, he]
  have aux {H : GroupScheme (Spec (CommRingCat.of K))} (j : H ⟶ overClosure L.group)
      (hj : SubgroupFunctor.range (j ≫ (L.actionAt 1).hom) = SubgroupFunctor.range j) :
      SubgroupFunctor.range ((j ≫ (inner x).hom) ≫ (L.actionAt 1).hom) =
        SubgroupFunctor.range (j ≫ (inner x).hom) := by
    rw [Category.assoc, hc, ← Category.assoc, SubgroupFunctor.range_comp_iso,
      hj, SubgroupFunctor.range_comp_iso j]
  refine ⟨⟨P.borel,P.torus,P.b ≫ (inner x).hom,P.t ≫ (inner x).hom,?_,
    aux P.b P.preservesBorel,aux P.t P.preservesTorus⟩,rfl⟩
  obtain ⟨hb,ht,d,hd⟩ := P.pair
  exact ⟨hb.comp_iso _, ht.comp_iso _, d, by rw [← Category.assoc,hd]⟩

variable [NumberField F]

theorem descends (x : Geom L.group) (hx : geomAut L.twist x = x)
    (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r) :
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ L.group),
      L.Admissible i ∧ SubgroupFunctor.range ((bc).map i) =
        SubgroupFunctor.range (S.geomT ≫ (inner x).hom) := by
  let j := S.geomT ≫ (inner x).hom
  have hm : IsMaximalTorus (T := geometric S.R.T) j := S.isMaximalTorus_geomT.comp_iso _
  have hG := L.quasiSplit.isConnectedReductive
  have := hG.isAffineHom
  have := S.isSplitTorus.smooth
  have : IsReduced (geometric S.R.T).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (geometric S.R.T).toGrp.X.hom
  have hr (p : rationalPoints (overClosure L.group)) :
      p ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) ↔
      ∃ a, geomEquiv L.group p = x * S.incl a * x⁻¹ := by
    have he (z : rationalPoints (overClosure S.R.T.toGrp)) :
        geomEquiv L.group (z ≫ j.hom.hom) = x * S.incl (geomEquiv S.R.T.toGrp z) * x⁻¹ := by
      change geomEquiv L.group (rationalPoints.map j z) = _
      have h := WeylPoints.atGeom_comp' S.geomT (inner x).hom (geomEquiv S.R.T.toGrp z)
      rw [inner_apply, show S.geomT = (bc).map S.R.t from rfl, ← WeylPoints.onPoints_eq_atGeom] at h
      unfold atGeom at h
      rw [MulEquiv.symm_apply_apply] at h
      exact h
    rw [SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨_,he z⟩
    · rintro ⟨a,ha⟩
      obtain ⟨z,rfl⟩ := (geomEquiv S.R.T.toGrp).surjective a
      exact ⟨z,(geomEquiv L.group).injective ((he z).trans ha.symm)⟩
  have h (σ : Gal F) (p : rationalPoints (overClosure L.group))
      (hp : p ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _))) :
      GaloisPointComparison.rationalConjugate F K L.group σ p ∈
        (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) := by
    obtain ⟨a,ha⟩ := (hr p).mp hp
    obtain ⟨r,hσ⟩ := hw σ
    obtain ⟨b,hb,_,_⟩ := hσ.1 (σ • a)
    refine (hr _).mpr ⟨b,?_⟩
    have he : geomEquiv L.group (GaloisPointComparison.rationalConjugate F K L.group σ p) =
        σ • geomEquiv L.group p :=
      GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate F K L.group σ p
    rw [he, ha, smul_mul', smul_mul',
      smul_inv', ← S.incl_smul, ← hb]
    group
  have hd := Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hm.2.1
    (Descent.GaloisInvariantClosedSubgroup.range_radicalGaloisHom_eq_of_points hm.2.1 h)
  obtain ⟨U,i,e,hi,_,he⟩ := hm.exists_descent_of_overlap_range_eq hd
  have eq : SubgroupFunctor.range ((bc).map i) = SubgroupFunctor.range j := by
    change (bc).map i = e.hom ≫ j at he
    rw [he, SubgroupFunctor.range_iso_comp]
  obtain ⟨P,hP⟩ := S.admissible.2
  obtain ⟨Q,hQ⟩ := conjugate_preserved x hx P
  refine ⟨U,i,⟨hi,Q,?_⟩,eq⟩
  change SubgroupFunctor.range S.geomT = _ at hP
  rw [eq,hQ]
  unfold j
  rw [SubgroupFunctor.range_comp_iso, SubgroupFunctor.range_comp_iso P.t, hP]

theorem obtain_torus_of_data (ht : TorusData L) (x : Geom L.group)
    (hx : geomAut L.twist x = x) (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r) :
    ∃ (T : EndoscopicTorus L) (t : geometric T.R.T ≅ geometric S.R.T),
      T.geomT = CommGroupScheme.groupHom t.hom ≫ S.geomT ≫ (inner x).hom := by
  obtain ⟨U,i,hi,he⟩ := descends x hx hw
  obtain ⟨T,hT⟩ := ht.1 U i hi
  have h : SubgroupFunctor.range T.geomT = SubgroupFunctor.range (S.geomT ≫ (inner x).hom) := by
    rw [← he, EndoscopicTorus.geomT, SubgroupFunctor.range_baseChangeHom,
      SubgroupFunctor.range_baseChangeHom, hT]
  have ha := T.isMaximalTorus_geomT.2.1
  have hb := S.isMaximalTorus_geomT.2.1.comp_iso (inner x)
  exact ⟨T,CommGroupScheme.isoOfGroupIso (ha.sourceIsoOfRangeEq hb h),
    (ha.sourceIsoOfRangeEq_hom_comp hb h).symm⟩

theorem obtain_torus (ht : EndoscopicPairStatement.{u}) (x : Geom L.group)
    (hx : geomAut L.twist x = x) (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r) :
    ∃ (T : EndoscopicTorus L) (t : geometric T.R.T ≅ geometric S.R.T),
      T.geomT = CommGroupScheme.groupHom t.hom ≫ S.geomT ≫ (inner x).hom :=
  obtain_torus_of_data (torusData_of_pair ht) x hx hw

end Langlands.Stabilization.TwistedElliptic.MarkedIndex
