import Langlands.Stabilization.TwistedElliptic.PinnedNormalizer
import Langlands.Stabilization.TwistedElliptic.PinnedChamberProof
import Langlands.Stabilization.TwistedElliptic.WeylAlignment
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof

/-! # Ambient transporters from conjugacy of restricted Borel pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Dynamic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylRestriction

variable {k : Type u} [Field k]
  {H G B : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

private theorem move_parabolic [IsAffineHom G.X.hom]
    (v : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (a : rationalPoints G) :
    a • parabolic v = parabolic (v ≫ (G.innerIso a).hom) := by
  let e := G.innerIso a
  have h := Affine.isRepresentedBy_parabolicHom v
  rw [parabolic_eq_comap_of_iso (v ≫ e.hom) e.symm, Iso.symm_hom, comp_hom_comp_inv,
    ← (h.comp_iso e).2, ← SubgroupFunctor.basePoint_smul_range, h.2]

set_option maxHeartbeats 800000 in
private theorem chamber [IsAffineHom G.X.hom] (p : SplitPinning G) (e : p.Iso p)
    {j : H ⟶ G} (hj : IsClosedSubgroup j)
    (hX : ∀ X : Additive (lieKernel G (CommRingCat.of k)),
      Lie.targetMapLinear e.groupIso.hom (CommRingCat.of k) X = X →
      X.toMul.val ∈ (SubgroupFunctor.range j).carrier _)
    {nu : cocharacterLattice p.torus}
    (hd : ∀ a ∈ p.base.support, 0 < latticePairing p.torus (p.rootDatum.root a) nu)
    {z v : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H}
    (hz : z ≫ j = CommGroupScheme.groupHom nu ≫ p.inclusion)
    (ht : centralizer (v ≫ j) = SubgroupFunctor.range p.inclusion)
    (hb : parabolic v = parabolic z) : parabolic (v ≫ j) = parabolic (z ≫ j) := by
  have := p.isConnectedReductive.smooth
  have hrep : (centralizer (v ≫ j)).IsRepresentedBy p.inclusion :=
    ⟨p.isMaximalTorus.2.1.mono_overHom, ht.symm⟩
  have hle := Dynamic.range_le_centralizer (v ≫ j)
  let psi : cocharacterLattice p.torus := Additive.ofMul (hrep.liftOfLE _ hle)
  have hw : CommGroupScheme.groupHom psi ≫ p.inclusion = v ≫ j := hrep.liftOfLE_comp _ hle
  have hr := isRegularCocharacter_of_centralizer_isRepresentedBy_torus p.isSplitTorus
    p.inclusion psi (by rw [hw]; exact hrep)
  rw [hz, ← hw]
  symm
  apply pinnedChamber p e nu psi hd hr
  intro X hfix hx
  obtain ⟨Y, hY⟩ := SubgroupFunctor.mem_range.mp (hX X hfix)
  rw [← hz, ← hY, ← SubgroupFunctor.mem_comap, ← parabolic_eq_comap_of_isClosedSubgroup z j hj] at hx
  rw [hw, ← hY, ← SubgroupFunctor.mem_comap, ← parabolic_eq_comap_of_isClosedSubgroup v j hj, hb]
  exact hx

variable [IsAlgClosed k]

set_option maxHeartbeats 800000 in
private theorem difference [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    {t : T.toGrp ⟶ G} (ht : IsMaximalTorus t)
    (v : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hv : centralizer v = SubgroupFunctor.range t) (a b : rationalPoints G)
    (hp : b • parabolic v = a • parabolic v)
    (hs : b • SubgroupFunctor.range t = a • SubgroupFunctor.range t) :
    a⁻¹ * b ∈ (SubgroupFunctor.range t).carrier (Over.mk (𝟙 _)) := by
  have := hG.smooth
  have := hG.connectedSpace
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have hb := (pair hG ht v hv).1
  have hr := (Affine.isRepresentedBy_parabolicHom v).2
  have hle : SubgroupFunctor.range t ≤ SubgroupFunctor.range (Affine.parabolicHom v) := by
    rw [hr, ← hv]
    exact centralizer_le_parabolic v
  rw [← maximalTorusCentralizer k G hG T t ht, mem_torusCentralizer_base_iff,
    ← mem_centralizerPoints]
  apply (weylBorelSimplyTransitive k G T t ht _ _ hb hle).2.2
  · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
      hs, inv_smul_smul]
  · rw [← SubgroupFunctor.basePoint_smul_range, hr, mul_smul, hp, inv_smul_smul]

end WeylRestriction

open WeylRestriction

set_option maxHeartbeats 1600000 in
/-- Ambient conjugacy of these regular cocharacters is realized in the subgroup
up to right multiplication of the conjugating point by the source torus. -/
theorem pinnedNormalizer : PinnedNormalizerStatement.{u} := by
  intro k _ _ G H _ p e j hH hj hX nu hd hr z hz T t ht v w hv x hx
  have hz' : centralizer (z ≫ j) = SubgroupFunctor.range p.inclusion := by
    rw [hz]
    exact centralizer_comp_eq_range_of_isRegular p.isConnectedReductive p.isSplitTorus
      p.inclusion p.isMaximalTorus nu hr
  have hw := move_centralizer _ ht hv (G.innerIso x)
  rw [hx] at hw
  obtain ⟨a, hpa, hta⟩ := align hH hj v z ht p.isMaximalTorus hv hz'
  obtain ⟨b, hpb, htb⟩ := align hH hj w z (ht.comp_iso (G.innerIso x)) p.isMaximalTorus hw hz'
  have ha := chamber p e hj hX hd hz (hta.trans hz') hpa
  have hb := chamber p e hj hX hd hz (htb.trans hz') hpb
  rw [Category.assoc, innerIso_hom_comp, ← Category.assoc] at ha hta hb htb
  refine ⟨b⁻¹ * a, ?_⟩
  rw [MonObj.mul_comp, GrpObj.inv_comp, mul_inv_rev, inv_inv, mul_assoc]
  apply difference p.isConnectedReductive ht (v ≫ j) hv
  · rw [mul_smul, move_parabolic, hx, move_parabolic, move_parabolic, ha, hb]
  · rw [mul_smul, SubgroupFunctor.basePoint_smul_range t x,
      SubgroupFunctor.basePoint_smul_range, SubgroupFunctor.basePoint_smul_range,
      ← move_centralizer _ (ht.comp_iso (G.innerIso x)) hw,
      ← move_centralizer _ ht hv, hta, htb]

end Langlands.Stabilization.TwistedElliptic
