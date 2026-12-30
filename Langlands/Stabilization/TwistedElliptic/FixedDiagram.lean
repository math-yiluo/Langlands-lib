import Langlands.Stabilization.TwistedElliptic.FixedProjection
import Langlands.Stabilization.TwistedElliptic.TorusClosedQuotientProof

/-! # Comparison of resolutions through their fixed subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 StableIndexCount

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [NumberField F]
  {I G J H : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} (R : TorusResolution i) {S : TorusResolution j}

/-- A projection of the ambient pair obtained by dividing both terms by
fixed subgroups, with anisotropic kernel on the first term. -/
structure FixedDiagram (w : R.Tsc.toGrp ⟶ R.Tsc.toGrp) (u : R.T.toGrp ⟶ R.T.toGrp) where
  pair : R.MovingPair
  first : FixedProjection w pair.q
  second : FixedProjection u R.v
  square : w ≫ R.r = R.r ≫ u

namespace FixedDiagram

variable {R} {w : R.Tsc.toGrp ⟶ R.Tsc.toGrp} {u : R.T.toGrp ⟶ R.T.toGrp}

omit [NumberField F] in
/-- Identify the kernel of the resolution quotient with the fixed subgroup
of the restricted endomorphism. -/
theorem comap_eq {a : G ⟶ G} (hu : u ≫ R.t = R.t ≫ a)
    (hf : R.S = SubgroupFunctor.range R.t ⊓ endomorphismFixedSubgroup a) :
    R.S.comap R.t = endomorphismFixedSubgroup u := by
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  refine SubgroupFunctor.ext fun X => Subgroup.ext fun x => ?_
  rw [SubgroupFunctor.mem_comap, hf, mem_endomorphismFixedSubgroup]
  change (x ≫ R.t.hom.hom ∈ (SubgroupFunctor.range R.t).carrier X ∧
    (x ≫ R.t.hom.hom) ≫ a.hom.hom = x ≫ R.t.hom.hom) ↔ _
  have hx : x ≫ R.t.hom.hom ∈ (SubgroupFunctor.range R.t).carrier X :=
    SubgroupFunctor.mem_range.mpr ⟨x,rfl⟩
  rw [and_iff_right hx, Category.assoc, ← Grp.comp_hom_hom, ← hu,
    Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- Construct the projection using a closed torus representing the fixed
subgroup of the endomorphism of the simply connected torus. -/
theorem exists_of_fixed {a : G ⟶ G} (hu : u ≫ R.t = R.t ≫ a)
    (hf : R.S = SubgroupFunctor.range R.t ⊓ endomorphismFixedSubgroup a)
    (hw : w ≫ R.r = R.r ≫ u)
    (ha : ∀ (K : CommGroupScheme (Spec (CommRingCat.of F))) (k : K.toGrp ⟶ R.Tsc.toGrp),
      IsTorus K.toGrp → IsClosedSubgroup k → SubgroupFunctor.range (k ≫ R.r ≫ R.t) ≤ R.S →
        IsAnisotropic K.toGrp)
    {K : CommGroupScheme (Spec (CommRingCat.of F))} {k : K.toGrp ⟶ R.Tsc.toGrp}
    (hK : IsTorus K.toGrp) (hk : IsClosedSubgroup k)
    (he : SubgroupFunctor.range k = endomorphismFixedSubgroup w) :
    Nonempty (R.FixedDiagram w u) := by
  have hc := comap_eq hu hf
  have hv : FixedProjection u R.v := by
    refine ⟨R.maxT.1, R.torusV, ?_⟩
    rw [← hc]
    exact R.quotient
  have han : IsAnisotropic K.toGrp := by
    apply ha K k hK hk
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ k.hom.hom ∈ (SubgroupFunctor.range k).carrier X :=
      SubgroupFunctor.mem_range.mpr ⟨y,rfl⟩
    rw [he, mem_endomorphismFixedSubgroup] at hy
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
      ← SubgroupFunctor.mem_comap, hc, mem_endomorphismFixedSubgroup,
      Category.assoc _ R.r.hom.hom, ← Grp.comp_hom_hom, ← hw, Grp.comp_hom_hom,
      ← Category.assoc, hy]
  obtain ⟨Q,q,hQ,hq⟩ := torusClosedQuotient F R.Tsc R.maxTsc.1 (SubgroupFunctor.range k)
    ⟨K.toGrp,k,hk.isRepresentedBy_range,hk⟩
  have hp : FixedProjection w q := ⟨R.maxTsc.1, hQ, he ▸ hq⟩
  obtain ⟨d,hd⟩ := hp.factor hv R.r hw
  obtain ⟨hinj,hker,hsurj⟩ := TorusQuotient.classes_exact hK R.maxTsc.1 hQ hk hq
  exact ⟨⟨⟨K,Q,k,q,d,hK,hQ,han,hd.symm,hinj,hker,hsurj⟩,hp,hv,hw⟩⟩

variable {w' : S.Tsc.toGrp ⟶ S.Tsc.toGrp} {u' : S.T.toGrp ⟶ S.T.toGrp}
  (P : R.FixedDiagram w u) (P' : S.FixedDiagram w' u') (M : PairLift R.r S.r)
  (ht : ∀ x, atGeom M.b.hom (onPoints u x) = onPoints u' (atGeom M.b.hom x))

include P P' ht

/-- Intertwining on the ambient torus forces intertwining on the simply
connected torus, by divisibility. -/
theorem sc (x : Geom R.Tsc.toGrp) :
    atGeom M.a.hom (onPoints w x) = onPoints w' (atGeom M.a.hom x) := by
  obtain ⟨n,hn,hk⟩ := M.bounded
  obtain ⟨y,rfl⟩ := geom_divisible R.maxTsc.1 hn x
  have h : onPoints S.r (atGeom M.a.hom (onPoints w y) / onPoints w' (atGeom M.a.hom y)) = 1 := by
    rw [map_div, div_eq_one, ← M.square, ← onPoints_comp, P.square, onPoints_comp, ht,
      M.square, ← onPoints_comp w' S.r, P'.square, onPoints_comp]
  have e := hk _ h
  rw [div_pow, div_eq_one] at e
  simpa only [atGeom, map_pow] using e

omit P in
/-- The same uniqueness argument applies to the corrections, because the
two torus actions are defined over the ground field. -/
theorem correction (σ : Gal F) (x : Geom R.T.toGrp) :
    atGeom (M.Z σ) (onPoints u x) = onPoints w' (atGeom (M.Z σ) x) := by
  obtain ⟨n,hn,hk⟩ := M.bounded
  obtain ⟨y,rfl⟩ := geom_divisible R.maxT.1 hn x
  obtain ⟨z,rfl⟩ := (MulAction.bijective σ).surjective y
  have h : onPoints S.r (atGeom (M.Z σ) (onPoints u (σ • z)) /
      onPoints w' (atGeom (M.Z σ) (σ • z))) = 1 := by
    rw [map_div, div_eq_one, ← onPoints_comp, P'.square, onPoints_comp]
    have e := M.defect σ (onPoints u z)
    rw [ht, ← onPoints_smul, M.defect, map_mul, ← onPoints_smul, ht] at e
    exact (mul_left_cancel e).symm
  have e := hk _ h
  rw [div_pow, div_eq_one] at e
  simpa only [atGeom, map_pow] using e

/-- Descend both isomorphisms and the correction, and recover the
geometric comparison of the projected pair. -/
theorem compare : Nonempty (P.pair.Comparison P'.pair) := by
  obtain ⟨a,ha⟩ := P.first.iso P'.first M.a (P.sc P' M ht)
  obtain ⟨b,hb⟩ := P.second.iso P'.second M.b ht
  obtain ⟨Z,hl,hZ⟩ := P.second.family P'.first M.Z M.lc (P'.correction M ht)
  have square (x : Geom P.pair.Q.toGrp) :
      atGeom b.hom (onPoints P.pair.d x) = onPoints P'.pair.d (atGeom a.hom x) := by
    obtain ⟨y, rfl⟩ := P.first.surjective x
    rw [← onPoints_comp, ← P.pair.factor, onPoints_comp, hb, M.square, ha,
      ← onPoints_comp P'.pair.q P'.pair.d, ← P'.pair.factor, onPoints_comp]
  have defect (σ : Gal F) (x : Geom R.V.toGrp) :
      σ • atGeom b.hom x = atGeom b.hom (σ • x) * onPoints P'.pair.d (atGeom (Z σ) (σ • x)) := by
    obtain ⟨y, rfl⟩ := P.second.surjective x
    rw [hb, ← onPoints_smul, ← onPoints_smul, hb, hZ, ← onPoints_comp P'.pair.q P'.pair.d,
      ← P'.pair.factor, onPoints_comp, M.defect, map_mul]
  let N : PairLift P.pair.d P'.pair.d := ⟨a,b,square,Z,hl,defect,
    P'.first.bounded P'.second P'.square P'.pair.factor M.bounded⟩
  exact ⟨PairLift.comparison P.pair P'.pair M N ha hb hZ⟩

/-- Equality of the elliptic indices from the comparison of ambient tori. -/
theorem d_eq (hR : IsAnisotropic R.Ssc.toGrp) (hS : IsAnisotropic S.Ssc.toGrp) :
    R.d = S.d := by
  obtain ⟨e⟩ := P.compare P' M ht
  exact movingPairComparison P.pair P'.pair e hR hS

end FixedDiagram
end Langlands.Stabilization.TwistedElliptic.TorusResolution
