import Langlands.Stabilization.TwistedElliptic.SignedRootPinned
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof

/-! # A fixed transporter for an invariant Borel pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
open Langlands.Geometry.Building.ChevalleyWeylAlignment

namespace Langlands.Stabilization.TwistedElliptic.SignedRoot

open GroupScheme GroupScheme.SplitPinning GaloisH1 Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

section Bruhat

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
local instance : p.rootDatum.IsReduced := p.isReduced
local instance : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
  SplitExistence.ChevalleyData.isTorsionFree_weight p.rootDatum
local instance : Fintype p.rootIndex := Fintype.ofFinite _

/-- The Bruhat cell argument for pinned fixed points only needs a toral
right discrepancy to determine the left unipotent and Weyl factors. -/
private theorem fixed_cell (θ : p.Iso p)
    {w : weylPerms p.base} {a q y : rationalPoints G}
    (ha : a ∈ RationalPoint.unipotent p.positiveCorootGm)
    (ha' : (pinnedWeylRepresentative p w : rationalPoints G)⁻¹ * a * pinnedWeylRepresentative p w ∈
      RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm))
    (hq : q ∈ RationalPoint.parabolic p.positiveCorootGm)
    (hy : y = a * pinnedWeylRepresentative p w * q)
    (hzC : y⁻¹ * rationalPoints.map θ.groupIso.hom y ∈ centralizerPoints p.inclusion) :
    rationalPoints.map θ.groupIso.hom a = a ∧
      rationalPoints.map θ.groupIso.hom (pinnedWeylRepresentative p w : rationalPoints G) =
        pinnedWeylRepresentative p w ∧
      rationalPoints.map θ.groupIso.hom q = q * (y⁻¹ * rationalPoints.map θ.groupIso.hom y) := by
  have hi := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  have hzP : y⁻¹ * rationalPoints.map θ.groupIso.hom y ∈
      RationalPoint.parabolic p.positiveCorootGm :=
    RationalPoint.levi_le_parabolic _ (mem_levi_of_mem_centralizerPoints hzC)
  set f := rationalPoints.map θ.groupIso.hom with hf
  set z := y⁻¹ * f y with hzdef
  set m := (pinnedWeylRepresentative p w : rationalPoints G) with hm
  have hχ := θ.positiveCorootGm_comp
  have hfa : f a ∈ RationalPoint.unipotent p.positiveCorootGm :=
    map_mem_unipotent_of_comp θ.groupIso hχ ha
  have hfq : f q ∈ RationalPoint.parabolic p.positiveCorootGm :=
    map_mem_parabolic_of_comp θ.groupIso hχ hq
  have hfy : f y = a * m * (q * z) := by
    rw [show a * m * (q * z) = a * m * q * z by group, ← hy, hzdef, mul_inv_cancel_left]
  have hfy' : f y = f a * f m * f q := by rw [hy, map_mul, map_mul]
  set N' : normalizerPoints p.inclusion :=
    (((reducedWord p.base w).map θ.simpleIndex).map p.titsNormalizerPoint).prod with hN'
  have hfm : f m = (N' : rationalPoints G) := θ.map_pinnedWeylRepresentative w
  have hcell : (N' : rationalPoints G) = ((f a)⁻¹ * a) * m * (q * z * (f q)⁻¹) := by
    rw [← hfm]
    calc f m = (f a)⁻¹ * (f a * f m * f q) * (f q)⁻¹ := by group
      _ = (f a)⁻¹ * (a * m * (q * z)) * (f q)⁻¹ := by rw [← hfy', hfy]
      _ = _ := by group
  have hmk := ((rationalBruhat k G p.isConnectedReductive p.torus p.inclusion hi
    p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum).2
    (pinnedWeylRepresentative p w) N').mp
    ⟨(f a)⁻¹ * a, mul_mem (inv_mem (RationalPoint.unipotent_le_parabolic _ hfa))
        (RationalPoint.unipotent_le_parabolic _ ha),
      q * z * (f q)⁻¹, mul_mem (mul_mem hq hzP) (inv_mem hfq), hcell⟩
  have hperm : p.normalizerRootIndexPerm (pinnedWeylRepresentative p w) =
      p.normalizerRootIndexPerm N' :=
    congrArg (p.isRootDatum.relativeRootEquiv.symm.permCongrHom.toMonoidHom.comp
      (relativeWeylRootPermutation p.inclusion)) hmk
  rw [normalizerRootIndexPerm_pinnedWeylRepresentative, hN', normalizerRootIndexPerm_list_prod,
    θ.wordPerm_map_simpleIndex, wordPerm_reducedWord] at hperm
  have hfm' : f m = m := θ.pinnedWeylRepresentative_map w hperm.symm
  have hfa' : m⁻¹ * f a * m ∈
      RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm) := by
    have h : f (m⁻¹ * a * m) ∈
        RationalPoint.unipotent (Dynamic.oppositeCocharacter p.positiveCorootGm) :=
      map_mem_unipotent_of_comp θ.groupIso (oppositeCocharacter_comp θ.groupIso hχ) ha'
    rwa [map_mul, map_mul, map_inv, hfm'] at h
  rw [hfm'] at hfy'
  have key := eq_of_mul_mul_eq hfa' ha' hfq (mul_mem hq hzP) (hfy'.symm.trans hfy)
  exact ⟨key.1, hfm', key.2⟩

/-- Remove the right torus factor to obtain a fixed point. -/
private theorem fixed_factor (θ : p.Iso p) (y : rationalPoints G)
    (hy : y⁻¹ * rationalPoints.map θ.groupIso.hom y ∈ centralizerPoints p.inclusion) :
    ∃ x l : rationalPoints G, y = x * l ∧ rationalPoints.map θ.groupIso.hom x = x ∧
      l ∈ centralizerPoints p.inclusion := by
  obtain ⟨w, a, q, ha, ha', hq, hyq⟩ := p.exists_eq_mul_pinnedWeylRepresentative_mul y
  obtain ⟨ha₁, hm, hq₁⟩ := fixed_cell θ ha ha' hq hyq hy
  obtain ⟨⟨u, l⟩, ⟨hu, hl, hq₂⟩, -⟩ := RationalPoint.existsUnique_unipotent_mul_levi
    p.positiveCorootGm hq
  let f := rationalPoints.map θ.groupIso.hom
  let z := y⁻¹ * f y
  have hz : z ∈ RationalPoint.levi p.positiveCorootGm := mem_levi_of_mem_centralizerPoints hy
  have hu' : u ∈ RationalPoint.unipotent p.positiveCorootGm := hu
  have hl' : l ∈ RationalPoint.levi p.positiveCorootGm := hl
  have he : q = u * l := hq₂
  have hfq : f q ∈ RationalPoint.parabolic p.positiveCorootGm :=
    map_mem_parabolic_of_comp θ.groupIso θ.positiveCorootGm_comp hq
  have hfu : f u ∈ RationalPoint.unipotent p.positiveCorootGm :=
    map_mem_unipotent_of_comp θ.groupIso θ.positiveCorootGm_comp hu'
  have hfl : f l ∈ RationalPoint.levi p.positiveCorootGm :=
    map_mem_levi_of_comp θ.groupIso θ.positiveCorootGm_comp hl'
  have hqz : f q = q * z := hq₁
  have h := (RationalPoint.existsUnique_unipotent_mul_levi p.positiveCorootGm hfq).unique
    (y₁ := (f u, f l)) (y₂ := (u, l * z))
    ⟨hfu, hfl, by change f q = f u * f l; rw [he, map_mul]⟩
    ⟨hu', mul_mem hl' hz, by change f q = u * (l * z); rw [hqz, he, mul_assoc]⟩
  have hu₁ : f u = u := (Prod.mk.inj h).1
  refine ⟨a * pinnedWeylRepresentative p w * u, l, ?_, ?_, ?_⟩
  · rw [hyq, he, ← mul_assoc]
  · rw [map_mul, map_mul, ha₁, hm, show rationalPoints.map θ.groupIso.hom u = u from hu₁]
  · rwa [p.levi_positiveCorootGm, ← p.centralizerPoints_eq_range] at hl'

end Bruhat

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}

open private EndoscopicTorus.conjugator_range from
  Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof

set_option maxHeartbeats 2200000 in
theorem fixed_alignment [IsAlgClosed F]
    {H B : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (p : SplitPinning H) (θ : p.Iso p) {b : B ⟶ H} {t : T.toGrp ⟶ H}
    (h : IsBorelPair b t)
    (hb : SubgroupFunctor.range (b ≫ θ.groupIso.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range (t ≫ θ.groupIso.hom) = SubgroupFunctor.range t) :
    ∃ v : H ≅ H, SubgroupFunctor.range (p.inclusion ≫ v.hom) = SubgroupFunctor.range t ∧
      v.hom ≫ θ.groupIso.hom = θ.groupIso.hom ≫ v.hom := by
  let := p.isConnectedReductive.smooth
  let := p.isConnectedReductive.connectedSpace
  let χ := p.positiveCorootGm
  let α := θ.groupIso
  have hχ : χ ≫ α.inv = χ := by
    rw [← show χ ≫ α.hom = χ from θ.positiveCorootGm_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, θ.positiveCorootGm_comp]
  have hz : Dynamic.centralizer χ = SubgroupFunctor.range p.inclusion :=
    (genericCentralizer F H p.isConnectedReductive p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) p.positiveCorootSum
      p.isGenericCocharacter_positiveCorootSum).trans
      (maximalTorusCentralizer F H p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
  let i := Dynamic.Affine.parabolicHom χ
  have hi := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hle : SubgroupFunctor.range p.inclusion ≤ Dynamic.parabolic χ :=
    hz.ge.trans (Dynamic.centralizer_le_parabolic _)
  have hB : IsBorelPair i p.inclusion := by
    refine ⟨?_,p.isMaximalTorus,_,hi.liftOfLE_comp _ hle⟩
    exact (regularCocharacterBorel F H p.isConnectedReductive p.torus p.inclusion
      p.isSplitTorus p.isMaximalTorus).1 p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum
        _ _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) hi
  have hBi : SubgroupFunctor.range (i ≫ α.hom) = SubgroupFunctor.range i := by
    rw [SubgroupFunctor.range_comp_iso, show SubgroupFunctor.range i = _ from hi.2]
    simpa only [Iso.symm_hom, hχ] using (Dynamic.parabolic_eq_comap_of_iso χ α.symm).symm
  have hTi : SubgroupFunctor.range (p.inclusion ≫ α.hom) = SubgroupFunctor.range p.inclusion := by
    rw [SubgroupFunctor.range_comp_iso, ← hz]
    simpa only [Iso.symm_hom, hχ] using (Dynamic.centralizer_eq_comap_of_iso χ α.symm).symm
  obtain ⟨g,e,f,he,hf⟩ := borelPairConjugacy F H _ _ _ _ _ _ _ _ hB h
  have hgB : SubgroupFunctor.range (i ≫ (H.innerIso g).hom) = SubgroupFunctor.range b := by
    rw [he, SubgroupFunctor.range_iso_comp]
  have hgT : SubgroupFunctor.range (p.inclusion ≫ (H.innerIso g).hom) = SubgroupFunctor.range t := by
    rw [hf]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso f) t
  let y := rationalPoints.map α.hom g
  have hy : g⁻¹ * y ∈ centralizerPoints p.inclusion := by
    have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    have hij : SubgroupFunctor.range p.inclusion ≤ SubgroupFunctor.range i := by
      rw [show SubgroupFunctor.range i = _ from hi.2]
      exact hle
    apply (weylBorelSimplyTransitive F H _ _ p.isMaximalTorus _ _ hB.1 hij).2.2
    · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
        show y • _ = _ from EndoscopicTorus.conjugator_range _ _ α g hTi ht hgT, inv_smul_smul]
    · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul,
        show y • _ = _ from EndoscopicTorus.conjugator_range _ _ α g hBi hb hgB, inv_smul_smul]
  obtain ⟨x, l, hx, hfix, hl⟩ := fixed_factor θ g hy
  refine ⟨H.innerIso x, ?_, ?_⟩
  · change p.inclusion ≫ (H.innerIso l).hom = p.inclusion at hl
    rw [hx, innerIso_mul_hom, ← Category.assoc, hl] at hgT
    exact hgT
  · rw [innerIso_hom_comp, ← rationalPoints.map_apply, hfix]

end Langlands.Stabilization.TwistedElliptic.SignedRoot
