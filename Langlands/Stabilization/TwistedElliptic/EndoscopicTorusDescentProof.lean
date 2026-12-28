import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescent
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Rational.RadicalGaloisInnerTransport
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Rational.TorusTransporterOrbit

/-! # Descent in the torus via a regular cocharacter

The stable centralizer contains the image of a cocharacter whose centralizer
is the chosen torus. Removing the inner action of a special cochain therefore
gives the required toral conjugators.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme GaloisH1 Endoscopy Endoscopy.SimultaneousTransfer Centralizer
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace EndoscopicTorus
variable {F : Type u} [Field F] {L : QuasiSplitChart F}

section Pinned

variable {k : Type u} [Field k]
variable {H : GroupScheme (Spec (CommRingCat.of k))}

private theorem same_range {U V : GroupScheme (Spec (CommRingCat.of k))} (i : U ⟶ H) (i' : V ⟶ H)
    (α : H ≅ H) (r g : rationalPoints H)
    (hi : SubgroupFunctor.range (i ≫ α.hom) = SubgroupFunctor.range i)
    (hi' : SubgroupFunctor.range (i' ≫ (adjointAt α r).hom) = SubgroupFunctor.range i')
    (hg : SubgroupFunctor.range (i ≫ (H.innerIso g).hom) = SubgroupFunctor.range i') :
    (r * rationalPoints.map α.hom g) • SubgroupFunctor.range i = g • SubgroupFunctor.range i := by
  have he := SubgroupFunctor.range_comp_eq_of_range_eq _ _ (adjointAt α r).hom hg
  rw [hi', Category.assoc, adjointAt, Iso.trans_hom, ← Category.assoc (H.innerIso g).hom,
    innerIso_hom_comp, Category.assoc, ← innerIso_mul_hom, ← Category.assoc,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi] at he
  rw [SubgroupFunctor.basePoint_smul_range, SubgroupFunctor.basePoint_smul_range, hg]
  exact he

variable [IsAlgClosed k] [IsAffineHom H.X.hom]

set_option maxHeartbeats 2000000 in
/-- A twist preserving a Borel pair fixes a cocharacter with that torus as centralizer. -/
theorem invariant_cocharacter (p : SplitPinning H) (θ : p.Iso p) (r : rationalPoints H)
    {B : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {b : B ⟶ H} {t : T.toGrp ⟶ H}
    (h : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ (adjointAt θ.groupIso r).hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ (adjointAt θ.groupIso r).hom) = SubgroupFunctor.range t) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H, χ ≫ (adjointAt θ.groupIso r).hom = χ ∧
      Dynamic.centralizer χ = SubgroupFunctor.range t := by
  let := p.isConnectedReductive.smooth
  let := p.isConnectedReductive.connectedSpace
  let χ := p.positiveCorootGm
  let α := θ.groupIso
  have hχ : χ ≫ α.hom = χ := θ.positiveCorootGm_comp
  have hχ' : χ ≫ α.inv = χ := by
    rw [← hχ, Category.assoc, Iso.hom_inv_id, Category.comp_id, hχ]
  have hz : Dynamic.centralizer χ = SubgroupFunctor.range p.inclusion := by
    exact (genericCentralizer k H p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) p.positiveCorootSum
      p.isGenericCocharacter_positiveCorootSum).trans
      (maximalTorusCentralizer k H p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
  let i := Dynamic.Affine.parabolicHom χ
  have hi := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hle : SubgroupFunctor.range p.inclusion ≤ Dynamic.parabolic χ :=
    hz.ge.trans (Dynamic.centralizer_le_parabolic _)
  have hB : IsBorelPair i p.inclusion := by
    refine ⟨?_,p.isMaximalTorus,_,hi.liftOfLE_comp _ hle⟩
    exact (regularCocharacterBorel k H p.isConnectedReductive p.torus p.inclusion
      p.isSplitTorus p.isMaximalTorus).1 p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum
        _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) hi
  have hBi : SubgroupFunctor.range (i ≫ α.hom) = SubgroupFunctor.range i := by
    rw [SubgroupFunctor.range_comp_iso, show SubgroupFunctor.range i = _ from hi.2]
    simpa only [Iso.symm_hom, hχ'] using (Dynamic.parabolic_eq_comap_of_iso χ α.symm).symm
  have hTi : SubgroupFunctor.range (p.inclusion ≫ α.hom) = SubgroupFunctor.range p.inclusion := by
    rw [SubgroupFunctor.range_comp_iso, ← hz]
    simpa only [Iso.symm_hom, hχ'] using (Dynamic.centralizer_eq_comap_of_iso χ α.symm).symm
  obtain ⟨g,e,f,he,hf⟩ := borelPairConjugacy k H _ _ _ _ _ _ _ _ hB h
  have hgB : SubgroupFunctor.range (i ≫ (H.innerIso g).hom) = SubgroupFunctor.range b := by
    rw [he, SubgroupFunctor.range_iso_comp]
  have hgT : SubgroupFunctor.range (p.inclusion ≫ (H.innerIso g).hom) = SubgroupFunctor.range t := by
    rw [hf]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso f) t
  let y := r * rationalPoints.map α.hom g
  have hy : g⁻¹ * y ∈ centralizerPoints p.inclusion := by
    have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have hij : SubgroupFunctor.range p.inclusion ≤ SubgroupFunctor.range i := by
      rw [show SubgroupFunctor.range i = _ from hi.2]
      exact hle
    apply (weylBorelSimplyTransitive k H _ _ p.isMaximalTorus _ _ hB.1 hij).2.2
    · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
        show y • _ = _ from same_range _ _ α r g hTi ht hgT, inv_smul_smul]
    · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul,
        show y • _ = _ from same_range _ _ α r g hBi hb hgB, inv_smul_smul]
  refine ⟨χ ≫ (H.innerIso g).hom, ?_, ?_⟩
  · change _ ≫ (α.hom ≫ (H.innerIso r).hom) = _
    rw [Category.assoc, ← Category.assoc (H.innerIso g).hom, innerIso_hom_comp,
      Category.assoc, ← innerIso_mul_hom, ← Category.assoc, hχ]
    have hfix : χ ≫ (H.innerIso (g⁻¹ * y)).hom = χ := by
      change p.inclusion ≫ (H.innerIso (g⁻¹ * y)).hom = p.inclusion at hy
      dsimp only [χ, SplitPinning.positiveCorootGm]
      rw [Category.assoc, hy]
    change χ ≫ (H.innerIso y).hom = _
    conv_lhs => rw [← mul_inv_cancel_left g y, innerIso_mul_hom, ← Category.assoc, hfix]
  · rw [← hgT, SubgroupFunctor.range_comp_iso, ← hz]
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      Dynamic.centralizer_eq_comap_of_iso (χ ≫ (H.innerIso g).hom) (H.innerIso g).symm

end Pinned

local notation "Ω" => AlgebraicClosure F
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of Ω)))

set_option maxHeartbeats 1000000 in
private theorem mem_closure_iff (Y : EndoscopicTorus L) (p : Geom L.group) :
    (geomEquiv L.group).symm p ∈
      (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map Y.R.t)).carrier pt ↔
    p ∈ Y.incl.range := by
  rw [SubgroupFunctor.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨geomEquiv Y.R.T.toGrp a, ?_⟩
    have he := GaloisPointComparison.baseChangeCoeffEquiv_map F Ω Y.R.t a
    exact he.symm.trans ((congrArg (geomEquiv L.group) ha).trans (MulEquiv.apply_symm_apply _ _))
  · rintro ⟨x,rfl⟩
    refine ⟨(geomEquiv Y.R.T.toGrp).symm x, ?_⟩
    apply (geomEquiv L.group).injective
    rw [MulEquiv.apply_symm_apply]
    have he := GaloisPointComparison.baseChangeCoeffEquiv_map F Ω Y.R.t
      ((geomEquiv Y.R.T.toGrp).symm x)
    exact he.trans (congrArg Y.incl ((geomEquiv Y.R.T.toGrp).apply_symm_apply x))

private theorem preserves_of_mem {q : Geom L.group}
    {H : GroupScheme (Spec (CommRingCat.of Ω))} (i : H ⟶ overClosure L.group)
    (hi : SubgroupFunctor.range (i ≫ (L.actionAt 1).hom) = SubgroupFunctor.range i)
    (hq : (geomEquiv L.group).symm q ∈ (SubgroupFunctor.range i).carrier pt) :
    SubgroupFunctor.range (i ≫ (L.actionAt q).hom) = SubgroupFunctor.range i := by
  simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one,
    innerIso_one_hom, Category.comp_id] at hi
  obtain ⟨a,ha⟩ := SubgroupFunctor.mem_range.mp hq
  rw [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, ← Category.assoc,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi, ← ha, range_comp_innerIso_of_mem]

set_option maxHeartbeats 1000000 in
/-- The pair witnessing admissibility is still preserved after twisting by a torus point. -/
theorem exists_preserved_pair (Y : EndoscopicTorus L) {q : Geom L.group}
    (hq : q ∈ Y.incl.range) : ∃ P : L.PreservedPair q,
      SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map Y.R.t) =
        SubgroupFunctor.range P.t := by
  obtain ⟨P,hP⟩ := Y.admissible.2
  rw [← Y.mem_closure_iff, hP] at hq
  have hle : SubgroupFunctor.range P.t ≤ SubgroupFunctor.range P.b := by
    obtain ⟨f,hf⟩ := P.pair.2.2
    rw [← hf]
    exact SubgroupFunctor.range_comp_le _ _
  exact ⟨⟨P.borel,P.torus,P.b,P.t,P.pair,
    preserves_of_mem P.b P.preservesBorel (hle _ hq),
    preserves_of_mem P.t P.preservesTorus hq⟩,hP⟩

variable [CharZero F]

set_option maxHeartbeats 1800000 in
private theorem cocharacter_mem_I {q : Geom L.group}
    (χ : (Gm (Spec (CommRingCat.of Ω))).toGrp ⟶ overClosure L.group)
    (hχ : χ ≫ (L.actionAt q).hom = χ) (a : rationalPoints (Gm (Spec (CommRingCat.of Ω))).toGrp) :
    geomEquiv L.group (a ≫ χ.hom.hom) ∈ L.I q := by
  let v := (geomEquiv L.group).symm q
  let C := full L.reductiveClosure L.twistClosure v
  have hle := (range_le_endomorphismFixedSubgroup_iff (L.actionAt q).hom χ).mpr hχ
  obtain ⟨f,hf⟩ : ∃ f : (Gm (Spec (CommRingCat.of Ω))).toGrp ⟶ C.group, f ≫ C.hom = χ :=
    ⟨_, C.represents.liftOfLE_comp χ hle⟩
  have : ConnectedSpace (Gm (Spec (CommRingCat.of Ω))).X.left := isSplitTorus_gm.connectedSpace
  have hfac : IdentityComponent.factor C.group f ≫ (identityComponentι C.group ≫ C.hom) = χ := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hf]
  have hr : SubgroupFunctor.range χ ≤ SubgroupFunctor.range (L.stableInclusion q) := by
    rw [← hfac]
    exact (SubgroupFunctor.range_comp_le _ _).trans
      (neutral_le_stable L.reductiveClosure L.twistClosure v)
  obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp (hr pt (SubgroupFunctor.mem_range.mpr ⟨a,rfl⟩))
  exact ⟨_,⟨z,hz⟩,rfl⟩

set_option maxHeartbeats 2200000 in
/-- A geometric point centralizing the stable centralizer lies in every
admissible torus model containing the given point. -/
theorem mem_range_of_centralizes_I (Y : EndoscopicTorus L) {q : Geom L.group}
    (hq : q ∈ Y.incl.range) {b : Geom L.group} (hb : ∀ t ∈ L.I q, b * t = t * b) :
    b ∈ Y.incl.range := by
  obtain ⟨P,hP⟩ := Y.exists_preserved_pair hq
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨d,e,he⟩ := L.preservesSplitting
  have hα : adjointAt e.groupIso ((geomEquiv L.group).symm q) = L.actionAt q := by
    rw [he]; rfl
  obtain ⟨χ,hχ,hcent⟩ := invariant_cocharacter d.pinning e ((geomEquiv L.group).symm q) P.pair
    (by rw [hα]; exact P.preservesBorel) (by rw [hα]; exact P.preservesTorus)
  rw [hα] at hχ
  rw [← Y.mem_closure_iff, hP, ← hcent, ← torusCentralizer_gm_eq_dynamicCentralizer,
    mem_torusCentralizer_base_iff]
  have : Smooth (Gm (Spec (CommRingCat.of Ω))).toGrp.X.hom := isSplitTorus_gm.smooth
  have : IsReduced (Gm (Spec (CommRingCat.of Ω))).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field Ω _
      (Gm (Spec (CommRingCat.of Ω))).toGrp.X.hom
  have h : (χ ≫ ((overClosure L.group).innerIso ((geomEquiv L.group).symm b)).hom).hom.hom =
      χ.hom.hom := by
    rw [Grp.comp_hom_hom]
    apply hom_ext_rationalPoints
    intro a
    rw [← Category.assoc, comp_innerIso_hom, constantPoint_self, mul_inv_eq_iff_eq_mul]
    apply (geomEquiv L.group).injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hb _ (cocharacter_mem_I χ hχ a)
  exact hom_ext_points fun U x => by rw [h]

private theorem fixed_of_mem_I {q c : Geom L.group} (hc : c ∈ L.I q) :
    (geomChart L.twist).conj c q = q := by
  obtain ⟨z,hz,rfl⟩ := hc
  have h := stable_le_full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) pt
    (SubgroupFunctor.mem_range.mpr hz)
  rw [mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, constantPoint_self, mul_inv_eq_iff_eq_mul] at h
  change (geomEquiv L.group z)⁻¹ * q * geomIso L.twistClosure (geomEquiv L.group z) = q
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  have e := congrArg (geomEquiv L.group) h
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at e
  exact e

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

set_option maxHeartbeats 1200000 in
/-- Remove the inner action of the special cochain on the stable centralizer. -/
theorem toralDescent_of_special (Y : EndoscopicTorus L) (x : Y.Points)
    (hs : D.IsSpecialPoint (Y.incl x)) : Y.ToralDescent D x := by
  obtain ⟨A,hA,ha⟩ := hs
  intro σ
  obtain ⟨c,hcI,hc'⟩ := ha.2 σ
  rw [hA] at hcI hc'
  have hb : c⁻¹ * A.a σ ∈ Y.incl.range := by
    apply Y.mem_range_of_centralizes_I (q := Y.incl x) ⟨x,rfl⟩
    intro t ht
    calc
      c⁻¹ * A.a σ * t = c⁻¹ * (A.a σ * t * (A.a σ)⁻¹) * A.a σ := by group
      _ = t * (c⁻¹ * A.a σ) := by rw [hc' t ht]; group
  obtain ⟨b,hb'⟩ := hb
  refine ⟨b,?_⟩
  have hd := A.descent σ
  rw [hA] at hd
  rw [hd, hb', TwistedSpace.conj_mul, fixed_of_mem_I ((L.I _).inv_mem hcI)]

end EndoscopicTorus

/-- Toral descent over fields of characteristic zero. -/
theorem endoscopicTorusDescent : EndoscopicTorusDescentStatement.{u} :=
  fun _ Y x => Y.toralDescent_of_special x

end Langlands.Stabilization.TwistedElliptic
