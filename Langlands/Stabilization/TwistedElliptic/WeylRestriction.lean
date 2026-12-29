import Langlands.GroupScheme.QuasiSemisimpleFixedProof
import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Rational.TorusCentralizerRegularCocharacter
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof

/-! # Restricting a regular cocharacter to a reductive subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylRestriction

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [IsAlgClosed k]

variable {H G : GroupScheme (Spec (CommRingCat.of k))} {S T : CommGroupScheme (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- A one-parameter subgroup is contained in some maximal torus. -/
theorem containing (hH : IsConnectedReductive H) (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ H) (w : cocharacterLattice S),
      IsMaximalTorus s ∧ CommGroupScheme.groupHom w ≫ s = z := by
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  obtain ⟨Z, i, p, hZ, hi, he⟩ := torusImageClosedTorusStatement k H _
    isSplitTorus_gm.isTorus z
  obtain ⟨S, s, hs, f, hf⟩ := exists_maximalTorus_extension_of_finiteType H i hZ hi
  refine ⟨S, s, Additive.ofMul (p ≫ f), hs, ?_⟩
  change (p ≫ f) ≫ s = z
  rw [Category.assoc, hf, he]

omit [IsAlgClosed k] in
set_option maxHeartbeats 700000 in
/-- If the ambient centralizer of `z` is a torus, its preimage is a maximal
 torus of the reductive subgroup. -/
theorem preimage (hH : IsConnectedReductive H) {j : H ⟶ G} (hj : IsClosedSubgroup j)
    (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) (t : T.toGrp ⟶ G)
    (hz : Dynamic.centralizer (z ≫ j) = SubgroupFunctor.range t) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ H), IsMaximalTorus s ∧
      SubgroupFunctor.range s = (SubgroupFunctor.range t).comap j := by
  obtain ⟨S, s, w, hs, rfl⟩ := containing hH z
  have hle : SubgroupFunctor.range s ≤ (SubgroupFunctor.range t).comap j := by
    rw [← hz, ← Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ _ hj]
    exact range_le_centralizer_groupHom_comp s w
  refine ⟨S, s, hs, le_antisymm hle ?_⟩
  rw [← maximalTorusCentralizer k H hH S s hs]
  intro U x hx V a y
  have hx' : (a ≫ x) ≫ j.hom.hom ∈ (SubgroupFunctor.range t).carrier V := by
    rw [Category.assoc]
    obtain ⟨v,hv⟩ := SubgroupFunctor.mem_range.mp
      (show x ≫ j.hom.hom ∈ (SubgroupFunctor.range t).carrier U from hx)
    exact SubgroupFunctor.mem_range.mpr ⟨a ≫ v, by rw [Category.assoc, hv]⟩
  have hy : (y ≫ s.hom.hom) ≫ j.hom.hom ∈ (SubgroupFunctor.range t).carrier V :=
    hle V (SubgroupFunctor.mem_range.mpr ⟨y,rfl⟩)
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp hx'
  obtain ⟨c, hc⟩ := SubgroupFunctor.mem_range.mp hy
  have := hj.mono_overHom
  apply (cancel_mono j.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, ← hb, ← hc, ← MonObj.mul_comp, ← MonObj.mul_comp,
    mul_comm b c]

/-- A cocharacter with maximal torus centralizer cuts out a Borel pair. -/
theorem pair (hH : IsConnectedReductive H) [IsAffineHom H.X.hom]
    {s : S.toGrp ⟶ H} (hs : IsMaximalTorus s) (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (hz : Dynamic.centralizer z = SubgroupFunctor.range s) :
    IsBorelPair (Dynamic.Affine.parabolicHom z) s := by
  have := hH.smooth
  have hS := hs.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hrep : (Dynamic.centralizer z).IsRepresentedBy s := ⟨hs.2.1.mono_overHom, hz.symm⟩
  have hle : SubgroupFunctor.range z ≤ Dynamic.centralizer z :=
    Dynamic.range_le_centralizer z
  let w : cocharacterLattice S := Additive.ofMul (hrep.liftOfLE z hle)
  have hw : CommGroupScheme.groupHom w ≫ s = z := hrep.liftOfLE_comp z hle
  have hr := isRegularCocharacter_of_centralizer_isRepresentedBy_torus hS s w (by rw [hw]; exact hrep)
  have hp := Dynamic.Affine.isRepresentedBy_parabolicHom z
  have hle' : SubgroupFunctor.range s ≤ Dynamic.parabolic z := by
    rw [← hz]
    exact Dynamic.centralizer_le_parabolic z
  refine ⟨?_, hs, hp.liftOfLE s hle', hp.liftOfLE_comp _ _⟩
  exact (regularCocharacterBorel k H hH S s hS hs).1 w hr _ _
    (Dynamic.Affine.isClosedSubgroup_parabolicHom z) (by rw [hw]; exact hp)

end Langlands.Stabilization.TwistedElliptic.WeylRestriction
