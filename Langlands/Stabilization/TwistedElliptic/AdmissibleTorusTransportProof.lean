import Langlands.Stabilization.TwistedElliptic.AdmissibleTorusTransport
import Langlands.Stabilization.TwistedElliptic.FixedWeylCorrectionProof
import Langlands.Stabilization.TwistedElliptic.PreservedPairTransportProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Transport through the torus of a preserved pinning -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution EndoscopicTorus
open Endoscopy.SimultaneousTransfer WeylPoints

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace AdmissibleTransport

variable {F : Type u} [Field F] {L : QuasiSplitChart F}
  {q : Geom L.group} {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

theorem pair_range (P : L.PreservedPair q) (t : T.toGrp ⟶ L.group)
    (ht : SubgroupFunctor.range ((bc).map t) = SubgroupFunctor.range P.t) :
    L.pairTorus q P = (onPoints t).range := by
  ext z
  obtain ⟨x,rfl⟩ := (geomEquiv L.group).surjective z
  rw [← mem_range_carrier_iff t x, ht, QuasiSplitChart.pairTorus]
  constructor
  · rintro ⟨a,ha,h⟩
    have he : a = x := (geomEquiv L.group).injective h
    subst x
    exact ha
  · intro h
    exact ⟨x,h,rfl⟩

theorem smul_range (t : T.toGrp ⟶ L.group) (σ : Gal F) (z : Geom L.group) :
    σ • z ∈ (onPoints t).range ↔ z ∈ (onPoints t).range := by
  have aux (τ : Gal F) {a : Geom L.group} (ha : a ∈ (onPoints t).range) :
      τ • a ∈ (onPoints t).range := by
    obtain ⟨b,rfl⟩ := ha
    exact ⟨τ • b,onPoints_smul t τ b⟩
  exact ⟨fun h => by simpa only [inv_smul_smul] using aux σ⁻¹ h, aux σ⟩

variable [NumberField F]

private theorem reference (L : QuasiSplitChart F) : Nonempty (EndoscopicTorus L) := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨D,e,he⟩ := L.preservesSplitting
  have he' : e.groupIso.hom = (bc).map L.twist.hom := congrArg Iso.hom he
  have ha : (L.actionAt 1).hom = (bc).map L.twist.hom := by
    rw [QuasiSplitChart.actionAt, adjointAt, map_one, Iso.trans_hom, innerIso_one_hom,
      Category.comp_id]
    rfl
  have hm : IsMaximalTorus (T := geometric D.torus) ((bc).map D.inclusion) := by
    apply (IsMaximalTorus.iso_comp_iff (T' := D.pinning.torus) (T := geometric D.torus)
      (CommGroupScheme.groupIso D.torusIso) _).mp
    have hh := D.pinning.isMaximalTorus
    rw [D.inclusion_eq] at hh
    exact hh
  have hT : IsTorus D.torus.toGrp :=
    IsTorus.of_baseChange (k := F) («K» := K) (T := D.torus.toGrp) hm.1
  have : IsAffineHom D.torus.toGrp.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine D.torus.toGrp.X.left := isAffine_of_isAffineHom D.torus.toGrp.X.hom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  have : Surjective (toAlgebraicClosure F) := (fieldExtension_fpqc F K).1
  have : Flat (toAlgebraicClosure F) := (fieldExtension_fpqc F K).2.1
  have hcl := IsClosedSubgroup.of_baseChange_of_isAffine (toAlgebraicClosure F)
    (i := D.inclusion) hm.2.1
  have ht : L.Admissible D.inclusion := by
    refine ⟨IsMaximalTorus.of_baseChange (k := F) («K» := K) hcl hm,
      ⟨_,_,_,_,D.pinning.isBorelPair_negativeBorelHom,?_,?_⟩,?_⟩
    · rw [ha, ← he']
      exact e.range_negativeBorelHom_comp
    · rw [ha, ← he', e.square]
      exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso e.torusIso) _
    · change _ = SubgroupFunctor.range D.pinning.inclusion
      rw [D.inclusion_eq]
      exact (SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso D.torusIso) _).symm
  obtain ⟨S,_⟩ := endoscopicTorusModel L D.torus D.inclusion ht
  exact ⟨S⟩

private theorem conjugated (S : EndoscopicTorus L) (x : Geom L.group)
    (hx : geomAut L.twist x = x) (hw : ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r) :
    ∃ Y : EndoscopicTorus L, ∀ z : Geom L.group, z ∈ Y.incl.range ↔
      x⁻¹ * z * x ∈ S.incl.range := by
  obtain ⟨U,i,hi,he⟩ := MarkedIndex.descends x hx hw
  obtain ⟨Y,hY⟩ := endoscopicTorusModel L U i hi
  have h : SubgroupFunctor.range Y.geomT =
      SubgroupFunctor.range (S.geomT ≫ (MarkedIndex.inner x).hom) := by
    rw [← he, EndoscopicTorus.geomT, SubgroupFunctor.range_baseChangeHom,
      SubgroupFunctor.range_baseChangeHom, hY]
  let m := S.geomT ≫ (MarkedIndex.inner x).hom
  have hmap (z : rationalPoints (overClosure S.R.T.toGrp)) :
      geomEquiv L.group (z ≫ m.hom.hom) = x * S.incl (geomEquiv S.R.T.toGrp z) * x⁻¹ := by
    have hh := atGeom_comp' S.geomT (MarkedIndex.inner x).hom (geomEquiv S.R.T.toGrp z)
    rw [MarkedIndex.inner_apply, EndoscopicTorus.geomT, ← onPoints_eq_atGeom] at hh
    unfold atGeom at hh
    rw [MulEquiv.symm_apply_apply] at hh
    exact hh
  refine ⟨Y,fun z => ?_⟩
  obtain ⟨p,rfl⟩ := (geomEquiv L.group).surjective z
  change geomEquiv L.group p ∈ (onPoints Y.R.t).range ↔ _
  rw [← mem_range_carrier_iff Y.R.t p]
  change p ∈ (SubgroupFunctor.range Y.geomT).carrier _ ↔ _
  rw [h,SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨geomEquiv S.R.T.toGrp a, by rw [hmap]; group⟩
  · rintro ⟨a,ha⟩
    obtain ⟨w,rfl⟩ := (geomEquiv S.R.T.toGrp).surjective a
    refine ⟨w,(geomEquiv L.group).injective ?_⟩
    rw [hmap,ha]
    group

end AdmissibleTransport

open AdmissibleTransport

theorem admissibleTorusTransport : AdmissibleTorusTransportStatement.{u} := by
  intro hw F _ _ L q P hq hP
  obtain ⟨S⟩ := reference L
  obtain ⟨Q,hQ⟩ := S.admissible.2
  have he : L.pairTorus 1 Q = S.incl.range := pair_range Q S.R.t hQ
  have hg (σ : Gal F) (z : Geom L.group) : σ • z ∈ L.pairTorus 1 Q ↔ z ∈ L.pairTorus 1 Q := by
    rw [he]
    exact smul_range S.R.t σ z
  obtain ⟨y,hr,hy,hn⟩ := preservedPairTransport P Q hq hP hg
  rw [he] at hr hy hn
  have hS := endoscopicTorusGeometric L S
  obtain ⟨x,hx,hc⟩ := fixedWeylCorrection hw S hS y hn
  have hw' (σ : Gal F) : ∃ r, S.Carries S (x⁻¹ * σ • x) r := by
    obtain ⟨r,hr'⟩ := carries_of_normalizer_class hS (hn σ).1 (hn σ).2
    have h := hr'.trans (carries_refl_of_mem_range (hc σ)).symm
    rw [show (y⁻¹ * σ • y * (σ • x)⁻¹ * x)⁻¹ * (y⁻¹ * σ • y) = x⁻¹ * σ • x by group] at h
    exact ⟨_,h⟩
  obtain ⟨Y,hY⟩ := conjugated S x hx hw'
  refine ⟨Y,y * x⁻¹, (hY _).mpr ?_, fun σ => (hY _).mpr ?_, fun z => ?_⟩
  · change x⁻¹ * ((y * x⁻¹)⁻¹ * q * geomAut L.twist (y * x⁻¹)) * x ∈ S.incl.range
    rw [map_mul, map_inv, hx, show x⁻¹ * ((y * x⁻¹)⁻¹ * q * (geomAut L.twist y * x⁻¹)) * x =
      y⁻¹ * q * geomAut L.twist y by group]
    exact hr
  · rw [smul_mul', smul_inv', show x⁻¹ * ((y * x⁻¹)⁻¹ * (σ • y * (σ • x)⁻¹)) * x =
      y⁻¹ * σ • y * (σ • x)⁻¹ * x by group]
    exact hc σ
  · rw [hY, ← hy, show y * x⁻¹ * z * (y * x⁻¹)⁻¹ = y * (x⁻¹ * z * x) * y⁻¹ by group]

end Langlands.Stabilization.TwistedElliptic
