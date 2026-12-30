import Langlands.Stabilization.TwistedElliptic.MWNeutral
import Langlands.Stabilization.TwistedElliptic.MWDynamic
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsOrbit
import Langlands.GroupScheme.Absolute.FixedTorusDynamicGalois
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Descent.ClosedSubgroups

/-! # The frame attached to a preserved rational splitting -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.TwistedElliptic.MW.Splitting
open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted Endoscopy.Weighted.DiagramPinnedNormalizerProof
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private def forgetIso {S : Scheme.{u}} {T U : CommGroupScheme S} (e : T ≅ U) : T.toGrp ≅ U.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
local notation "K" => AlgebraicClosure F
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "b₀" => algebraBaseMap F K

section Descent
variable [IsAffineHom L.group.X.hom]

omit [CharZero F] in
private theorem maximal (d : GaloisCompatiblePinningData F K L.group) : IsMaximalTorus d.inclusion := by
  have ht : IsMaximalTorus (T := (CommGroupScheme.baseChange b₀).obj d.torus)
      ((GroupScheme.baseChange b₀).map d.inclusion) := by
    apply (IsMaximalTorus.iso_comp_iff (forgetIso d.torusIso) _).mp
    rw [show (forgetIso d.torusIso).hom = CommGroupScheme.groupHom d.torusIso.hom from rfl,
      ← d.inclusion_eq]
    exact d.pinning.isMaximalTorus
  have hT := IsTorus.of_baseChange («K» := K) (T := d.torus.toGrp) ht.1
  have := hT.isRelativeTorus.isAffineHom
  let : IsAffine d.torus.toGrp.X.left := isAffine_of_isAffineHom d.torus.toGrp.X.hom
  let : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  let : Flat b₀ := (fieldExtension_fpqc F K).2.1
  let : Surjective b₀ := (fieldExtension_fpqc F K).1
  exact IsMaximalTorus.of_baseChange («K» := K)
    (IsClosedSubgroup.of_baseChange_of_isAffine b₀ ht.2.1) ht

omit [CharZero F] in
private theorem inclusion_range (d : GaloisCompatiblePinningData F K L.group) :
    SubgroupFunctor.range ((GroupScheme.baseChange b₀).map d.inclusion) =
      SubgroupFunctor.range d.pinning.inclusion := by
  rw [d.inclusion_eq]
  exact (SubgroupFunctor.range_iso_comp (forgetIso d.torusIso) _).symm

omit [CharZero F] in
/-- Strict dominance can be checked on the simple roots. -/
private theorem regular_of_positive {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (p : SplitPinning H) (νs : cocharacterLattice p.torus)
    (hd : ∀ a ∈ p.base.support, 0 < latticePairing p.torus (p.rootDatum.root a) νs) :
    IsRegularCocharacter p.inclusion νs := by
  intro α hα
  rw [← p.isRootDatum.2.1] at hα
  obtain ⟨i, rfl⟩ := hα
  let := p.rootDatum.indexNeg
  have h (a : p.rootIndex) : p.base.IsPos a ↔ 0 < latticePairing p.torus (p.rootDatum.root a) νs := by
    rw [← p.isRootDatum.1] at hd ⊢
    exact RootPairing.Base.isPos_iff_positive_functional p.rootDatum p.base
      (p.rootDatum.flip.toLinearMap νs) hd a
  rcases RootPairing.Base.IsPos.or_neg p.base i with hi | hi
  · exact ((h i).mp hi).ne'
  · have hn := (h _).mp hi
    change 0 < latticePairing p.torus (p.rootDatum.root (p.rootDatum.reflectionPerm i i)) νs at hn
    rw [p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_self, map_neg,
      LinearMap.neg_apply] at hn
    exact (neg_pos.mp hn).ne

omit [CharZero F] in
private theorem rational_chamber [IsAffineHom (overClosure L.group).X.hom]
    (d : GaloisCompatiblePinningData F K L.group)
    (ν : cocharacterLattice d.pinning.torus)
    (hr : IsRegularCocharacter d.pinning.inclusion ν)
    (hd : ∀ a ∈ d.pinning.base.support,
      0 ≤ latticePairing d.pinning.torus (d.pinning.rootDatum.root a) ν) (σ : Gal F) :
    SubgroupFunctor.galoisTransport F K L.group σ
      (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ d.pinning.inclusion)) =
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ d.pinning.inclusion) := by
  let c := cocharacterLattice.congr d.torusIso
  let νs := c.symm (cocharacterLattice.galoisRepresentation F K d.torus σ (c ν))
  have hμ : cocharacterLattice.congr d.torusIso νs =
      cocharacterLattice.galoisRepresentation F K d.torus σ (c ν) := c.apply_symm_apply _
  have hpos (a : d.pinning.rootIndex) (ha : a ∈ d.pinning.base.support) :
      0 < latticePairing d.pinning.torus (d.pinning.rootDatum.root a) νs := by
    obtain ⟨i, hi⟩ := (d.action σ).surjective ⟨a, ha⟩
    have he : (d.action σ i).val = a := congrArg Subtype.val hi
    rw [← he, ← latticePairing_congr d.torusIso, hμ, d.action_root]
    unfold c
    rw [latticePairing_galoisRepresentation, latticePairing_congr]
    apply lt_of_le_of_ne (hd i i.property)
    exact (hr _ (d.pinning.isRootDatum.2.1 ▸ Set.mem_range_self i.val)).symm
  have he := parabolic_eq_of_dominant d.pinning (regular_of_positive d.pinning νs hpos)
    (fun a ha => (hpos a ha).le) hr hd
  have e (ψ : cocharacterLattice d.pinning.torus) :
      CommGroupScheme.groupHom ψ ≫ d.pinning.inclusion =
        CommGroupScheme.groupHom (cocharacterLattice.congr d.torusIso ψ) ≫
          (GroupScheme.baseChange b₀).map d.inclusion := by
    rw [d.inclusion_eq, ← Category.assoc]
    rfl
  rw [e νs, hμ, cocharacterLattice.galoisRepresentation_apply,
    cocharacterLattice.groupHom_transport_comp,
    Dynamic.parabolic_transportCocharacter_eq_descentTransport] at he
  conv_lhs => rw [e ν]
  exact he

end Descent

omit [CharZero F] in
/-- A preserved torus, expressed in the two point conventions. -/
theorem range_eq {T : EndoscopicTorus L} (P : L.PreservedPair 1)
    (h : SubgroupFunctor.range T.geomT = SubgroupFunctor.range P.t) :
    T.incl.range = L.pairTorus 1 P := by
  ext x
  obtain ⟨y, rfl⟩ := (geomEquiv L.group).surjective x
  change geomEquiv L.group y ∈ (onPoints T.R.t).range ↔ _
  rw [← WeylPoints.mem_range_carrier_iff]
  change y ∈ (SubgroupFunctor.range T.geomT).carrier pt ↔ _
  rw [h]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (geomEquiv L.group).injective he ▸ hz

private theorem lifts {T : EndoscopicTorus L} [IsAffineHom (overClosure L.group).X.hom]
    (p : SplitPinning (overClosure L.group)) (θ : p.Iso p) (he : θ.groupIso = L.twistClosure)
    (h : T.incl.range = (rationalPoints.map p.inclusion).range.map (geomEquiv L.group).toMonoidHom)
    (hw : T.WeylProperties) (w : MulAut T.Target) (hw' : w ∈ T.weyl) :
    ∃ n, T.Carries T n w ∧ geomAut L.twist n = n := by
  let C := Neutral.C L 1
  let i := identityComponentι C.group ≫ C.hom
  have ha : L.actionAt 1 = θ.groupIso := by
    rw [he]
    apply Iso.ext
    simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
      Category.comp_id]
  have hrep : (endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy C.hom := by
    rw [← ha]
    exact C.represents
  have hi : IsConnectedFixed ⟨θ.groupIso⟩ i :=
    ⟨inferInstance, C.group, C.hom, identityComponentι C.group, hrep, inferInstance, rfl⟩
  have htr : SubgroupFunctor.range (p.inclusion ≫ θ.groupIso.hom) =
      SubgroupFunctor.range p.inclusion := by
    rw [θ.square]
    exact SubgroupFunctor.range_iso_comp (forgetIso θ.torusIso) p.inclusion
  have := L.reductiveClosure.smooth
  have hJ := fixedNeutralReductive L.reductiveClosure p.inclusion p.isMaximalTorus
    θ.groupIso htr C.hom hrep
  let E := geomEquiv L.group
  have mem (g : rationalPoints (overClosure L.group)) :
      E g ∈ T.incl.range ↔ g ∈ (rationalPoints.map p.inclusion).range := by
    rw [h]
    constructor
    · rintro ⟨y, hy, he'⟩
      exact E.injective he' ▸ hy
    · exact fun hg => ⟨_, hg, rfl⟩
  obtain ⟨x, hx⟩ := hw'
  obtain ⟨g, rfl⟩ := E.surjective x
  have norm {y : rationalPoints (overClosure L.group)} {v : MulAut T.Target}
      (hy : T.Carries T (E y) v) (t : rationalPoints p.torus.toGrp) :
      ∃ u, y * rationalPoints.map p.inclusion t * y⁻¹ = rationalPoints.map p.inclusion u := by
    have h0 := (mem _).mpr (show rationalPoints.map p.inclusion t ∈
      (rationalPoints.map p.inclusion).range from ⟨_, rfl⟩)
    have hn := (hy.normalizes _).mp h0
    rw [← map_inv, ← map_mul, ← map_mul, mem] at hn
    exact ⟨hn.choose, hn.choose_spec.symm⟩
  have hm : T.Carries T (E g⁻¹) w⁻¹ := by rw [map_inv]; exact hx.symm
  have hc (t : rationalPoints p.torus.toGrp) :
      rationalPoints.map θ.groupIso.hom (g * rationalPoints.map p.inclusion t * g⁻¹) =
        g * rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion t) * g⁻¹ := by
    have eq (y : rationalPoints (overClosure L.group)) :
        E (rationalPoints.map θ.groupIso.hom y) = geomAut L.twist (E y) := by
      rw [he]
      simp only [geomAut, geomIso, MulEquiv.trans_apply, E, MulEquiv.symm_apply_apply]
      rfl
    obtain ⟨a, ha'⟩ := (mem _).mpr (show rationalPoints.map p.inclusion t ∈
      (rationalPoints.map p.inclusion).range from ⟨_, rfl⟩)
    obtain ⟨b, hb, hb', _⟩ := hx.1 a
    apply E.injective
    rw [eq]
    simp only [map_mul E, map_inv E, eq, ← ha', hb, ← T.geometric.2.2.1, hb']
  obtain ⟨y, t, hgt⟩ := DynamicBorel.pinned_factor p θ hJ i hi g (norm hx)
    (by simpa only [inv_inv] using norm hm) hc
  have ht := (hw.2 _).mpr ((mem _).mpr ⟨t, rfl⟩)
  have hcy : T.Carries T (E g * (E (rationalPoints.map p.inclusion t))⁻¹) (w * 1⁻¹) :=
    ht.symm.trans hx
  rw [hgt, map_mul, mul_inv_cancel_right, inv_one, mul_one] at hcy
  refine ⟨_, hcy, ?_⟩
  have hf := Neutral.fixed (q := (1 : Geom L.group))
    (n := E (rationalPoints.map i y)) (L := L) ⟨_, ⟨y, rfl⟩, rfl⟩
  change _⁻¹⁻¹ * 1 * geomAut L.twist _⁻¹ = 1 at hf
  rw [inv_inv, mul_one, map_inv, mul_inv_eq_one] at hf
  exact hf.symm

omit [CharZero F] in
theorem borel_mem (P : L.PreservedPair 1) (x : rationalPoints (overClosure L.group)) :
    geomEquiv L.group x ∈ borel P ↔ x ∈ (SubgroupFunctor.range P.b).carrier pt := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (geomEquiv L.group).injective he ▸ hy
  · exact fun hx => ⟨_, hx, rfl⟩

/-- Use the dominant chamber of the given pinned torus. Both the twist and the
coefficient action preserve this chamber. -/
theorem frame (L : QuasiSplitChart F) : Nonempty (Frame L) := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨d, e, he⟩ := L.preservesSplitting
  let p := d.pinning
  obtain ⟨ν, hr, hf, hd⟩ := exists_regular_fixed_dominant p e
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let b := Dynamic.Affine.parabolicHom χ
  have hrep := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hclosed := Dynamic.Affine.isClosedSubgroup_parabolicHom χ
  have hb := (regularCocharacterBorel K _ L.reductiveClosure p.torus p.inclusion
    p.isSplitTorus p.isMaximalTorus).1 ν hr _ b hclosed hrep
  have : Mono b.hom.hom := hclosed.mono_overHom
  have hpair : IsBorelPair b p.inclusion := by
    refine ⟨hb, p.isMaximalTorus, EndoscopicTorus.exists_lift_of_range_le b p.inclusion ?_⟩
    rw [hrep.2]
    exact range_le_parabolic p.inclusion ν
  have ha : (L.actionAt 1).hom = e.groupIso.hom := by
    rw [he]
    simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
      Category.comp_id, QuasiSplitChart.twistClosure]
  have hχ : χ ≫ e.groupIso.hom = χ := by
    dsimp only [χ]
    rw [Category.assoc, e.square, ← Category.assoc]
    exact congrArg (fun y => CommGroupScheme.groupHom y ≫ p.inclusion) hf
  have hpb : SubgroupFunctor.range (b ≫ (L.actionAt 1).hom) = SubgroupFunctor.range b := by
    rw [ha, (hrep.comp_iso e.groupIso).2, hrep.2]
    have hx := Dynamic.parabolic_eq_comap_of_iso (χ ≫ e.groupIso.hom) e.groupIso.symm
    rw [Iso.symm_hom, Category.assoc χ, Iso.hom_inv_id, Category.comp_id, hχ] at hx
    exact hx.symm
  have hpt : SubgroupFunctor.range (p.inclusion ≫ (L.actionAt 1).hom) =
      SubgroupFunctor.range p.inclusion := by
    rw [ha, e.square]
    exact SubgroupFunctor.range_iso_comp (forgetIso e.torusIso) p.inclusion
  let P : L.PreservedPair 1 := ⟨_, p.torus, b, p.inclusion, hpair, hpb, hpt⟩
  have had : L.Admissible d.inclusion :=
    ⟨maximal (L := L) d, P, inclusion_range (L := L) d⟩
  obtain ⟨T, hT⟩ := endoscopicTorusModel L d.torus d.inclusion had
  have ht : T.incl.range = L.pairTorus 1 P := by
    apply range_eq
    rw [EndoscopicTorus.geomT, ← SubgroupFunctor.range_baseChange, hT,
      SubgroupFunctor.range_baseChange]
    exact inclusion_range (L := L) d
  obtain ⟨g⟩ := T.nonempty_geom
  have hw := T.weylProperties T.geometric g.orbitProperties
  refine ⟨⟨T, T.geometric, hw, P, ht, ?_, lifts p e he ht hw⟩⟩
  intro σ x
  obtain ⟨y, rfl⟩ := (geomEquiv L.group).surjective x
  have hy : geomEquiv L.group (GaloisPointComparison.rationalConjugate F K L.group σ y) =
      σ • geomEquiv L.group y :=
    GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate F K L.group σ y
  rw [← hy,
    borel_mem, borel_mem]
  have hgal : SubgroupFunctor.galoisTransport F K L.group σ (SubgroupFunctor.range P.b) =
      SubgroupFunctor.range P.b := by
    change SubgroupFunctor.galoisTransport F K L.group σ (SubgroupFunctor.range b) =
      SubgroupFunctor.range b
    rw [hrep.2]
    exact rational_chamber (L := L) d ν hr hd σ
  have hmem := GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff F K L.group σ
    (SubgroupFunctor.range P.b) y
  rw [hgal] at hmem
  exact hmem

end Langlands.Stabilization.TwistedElliptic.MW.Splitting
