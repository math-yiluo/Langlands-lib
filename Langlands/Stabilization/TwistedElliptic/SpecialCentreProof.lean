import Langlands.Stabilization.TwistedElliptic.PinnedFixedCocharacters
import Langlands.Stabilization.TwistedElliptic.PreservedPairCentre
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps
import Langlands.Stabilization.TwistedElliptic.StableIndexCount

/-! # The centre of the auxiliary group of a special point -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Endoscopy.SimultaneousTransfer Centralizer PreservedPairCentre
universe u
set_option backward.isDefEq.respectTransparency false

namespace SpecialCentre
section
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (e : p.Iso p)
local notation "S" => Spec (CommRingCat.of k)

/-- Transport an invariant cocharacter to a fixed cocharacter of the
centralizer, then use connectedness of its source. -/
private theorem fixed_torus_in_stable (q x : rationalPoints G)
    (hj : (p.inclusion ≫ (G.innerIso x).hom) ≫ (adjointAt e.groupIso q).hom =
      CommGroupScheme.groupHom e.torusIso.hom ≫ p.inclusion ≫ (G.innerIso x).hom)
    (t : rationalPoints p.torus.toGrp)
    (ht : rationalPoints.map (p.inclusion ≫ (G.innerIso x).hom) t ∈
      (SubgroupFunctor.range (full p.isConnectedReductive e.groupIso q).hom).carrier (Over.mk (𝟙 S))) :
    rationalPoints.map (p.inclusion ≫ (G.innerIso x).hom) t ∈
      stablePoints p.isConnectedReductive e.groupIso q := by
  let j := p.inclusion ≫ (G.innerIso x).hom
  let C := full p.isConnectedReductive e.groupIso q
  let H := (neutralPoints C.hom).comap (rationalPoints.map j)
  have ht' : rationalPoints.map (CommGroupScheme.groupHom e.torusIso.hom) t = t := by
    have hi : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
    have hi' : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
    have hm : Mono j.hom.hom := by
      unfold j
      rw [Grp.comp_hom_hom]
      infer_instance
    apply (cancel_mono j.hom.hom).mp
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom]
    change j ≫ (adjointAt e.groupIso q).hom = CommGroupScheme.groupHom e.torusIso.hom ≫ j at hj
    rw [← hj, Grp.comp_hom_hom, ← Category.assoc]
    rw [C.represents.2, mem_endomorphismFixedSubgroup] at ht
    exact ht
  have hH (ν : cocharacterLattice p.torus) (hν : cocharacterLattice.congr e.torusIso ν = ν)
      (a : kˣ) : p.torusCocharacterPoint ν a ∈ H := by
    have he : (CommGroupScheme.groupHom ν ≫ j) ≫ (adjointAt e.groupIso q).hom =
        CommGroupScheme.groupHom ν ≫ j := by
      rw [Category.assoc, hj, ← Category.assoc]
      change CommGroupScheme.groupHom (ν ≫ e.torusIso.hom) ≫ j = _
      rw [cocharacterLattice.congr_apply] at hν
      rw [hν]
    have h := fixed_implies_neutral p.isConnectedReductive e.groupIso q _ he
      ((Gm.affinePointsEquiv (𝟙 S)).symm a)
    rw [Grp.comp_hom_hom, ← Category.assoc] at h
    exact h
  obtain ⟨y, hy, hz⟩ := PinnedFixedCocharacters.correct p e t ht' H hH
  have hdy : rationalPoints.map j y ∈ (SubgroupFunctor.range C.hom).carrier (Over.mk (𝟙 S)) := by
    rw [C.represents.2]
    exact stable_le_full p.isConnectedReductive e.groupIso q _
      (neutral_le_stable p.isConnectedReductive e.groupIso q _ hy)
  apply (StableGroupTransport.stable_points_product p.isConnectedReductive e.groupIso q _).mpr
  refine ⟨rationalPoints.map j (t / y), ⟨?_, ?_⟩, rationalPoints.map j y, hy, ?_⟩
  · unfold j
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    exact (mem_center_comp_iso_iff (G.innerIso x) _).mpr hz
  · rw [map_div]
    exact ((SubgroupFunctor.range C.hom).carrier _).div_mem ht hdy
  · rw [map_div, div_mul_cancel]

set_option maxHeartbeats 600000 in
/-- After carrying the pinned Borel pair to the preserved one, the discrepancy
between the two actions centralizes the pinned torus. -/
private theorem stable_of_preserved (q : rationalPoints G)
    {B : GroupScheme S} {T : CommGroupScheme S}
    {i : B ⟶ G} {j : T.toGrp ⟶ G} (h : IsBorelPair i j)
    (hi : SubgroupFunctor.range (i ≫ (adjointAt e.groupIso q).hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ (adjointAt e.groupIso q).hom) = SubgroupFunctor.range j)
    (b : rationalPoints G) (hb : ∀ a ∈ neutralPoints (full p.isConnectedReductive e.groupIso q).hom,
      b * a = a * b)
    (hf : b ∈ (SubgroupFunctor.range (full p.isConnectedReductive e.groupIso q).hom).carrier
      (Over.mk (𝟙 S))) : b ∈ stablePoints p.isConnectedReductive e.groupIso q := by
  let hG := p.isConnectedReductive
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨x, φ, ψ, hx, ht⟩ := borelPairConjugacy k G _ _ _ _ _ _ i j p.isBorelPair_negativeBorelHom h
  have hb' := conjugated_range e.groupIso q x φ hx e.range_negativeBorelHom_comp hi
  have ht' := conjugated_range e.groupIso q x (CommGroupScheme.groupIso ψ) ht (by
    rw [e.square]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso e.torusIso) _) hj
  have hd := pair_centralizes hG p.isBorelPair_negativeBorelHom _ _ hb' ht'
  have hs : (p.inclusion ≫ (G.innerIso x).hom) ≫ (adjointAt e.groupIso q).hom =
      CommGroupScheme.groupHom e.torusIso.hom ≫ p.inclusion ≫ (G.innerIso x).hom := by
    have hd' := congrArg (fun f => f ≫ (G.innerIso x).hom) hd
    rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left,
      rationalPoints.mapEquiv_apply, rationalPoints.map_apply] at hd'
    rw [adjointAt, Iso.trans_hom, Category.assoc, ← Category.assoc (G.innerIso x).hom,
      innerIso_hom_comp, Category.assoc e.groupIso.hom, ← innerIso_mul_hom,
      ← Category.assoc, e.square, Category.assoc, hd']
  have hm : b ∈ (SubgroupFunctor.range (p.inclusion ≫ (G.innerIso x).hom)).carrier (Over.mk (𝟙 S)) := by
    change p.inclusion ≫ (G.innerIso x).hom = (CommGroupScheme.groupIso ψ).hom ≫ j at ht
    rw [ht, SubgroupFunctor.range_iso_comp]
    exact mem_preserved_torus p e q h hi hj b hb
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hm
  exact fixed_torus_in_stable p e q x hs t hf

end

variable {F : Type u} [Field F] [CharZero F] (L : QuasiSplitChart F) (q : Geom L.group)

omit [CharZero F] in
private theorem full_iff (b : rationalPoints (overClosure L.group)) :
    b ∈ (SubgroupFunctor.range (full L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm q)).hom).carrier (Over.mk (𝟙 _)) ↔
      (geomChart L.twist).conj (geomEquiv L.group b) q = q := by
  rw [StableIndexCount.mem_full_iff, constantPoint_self, mul_inv_eq_iff_eq_mul,
    ← (geomEquiv L.group).injective.eq_iff, map_mul, map_mul, MulEquiv.apply_symm_apply]
  change _ ↔ (geomEquiv L.group b)⁻¹ * q * geomIso L.twistClosure (geomEquiv L.group b) = q
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, geomIso, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  rfl

private theorem stable_le_J (P : L.PreservedPair q) : L.I q ≤ L.J q := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨z, hz, d, hd, rfl⟩ := (StableGroupTransport.stable_points_product
    L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) b).mp hb
  rw [map_mul]
  apply (L.J q).mul_mem
  · apply (show L.pairTorus q P ≤ L.J q from le_sup_of_le_right (le_iSup _ P))
    refine ⟨z, ?_, rfl⟩
    let C := centerInMaximalTorus L.reductiveClosure P.t P.pair.2.1
    have h : z ∈ (SubgroupFunctor.range (CommGroupScheme.groupHom C.torusMap ≫ P.t)).carrier
        (Over.mk (𝟙 _)) := by
      rw [C.isCenter.2]
      exact hz.1
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp h
    refine ⟨t ≫ (CommGroupScheme.groupHom C.torusMap).hom.hom, ?_⟩
    rw [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  · exact (show L.connectedPoints q ≤ L.J q from le_sup_left) ⟨_, hd, rfl⟩

private theorem center_fixed_mem_I (P : L.PreservedPair q) (b : Geom L.group)
    (hb : b ∈ L.centerJ q) (hf : (geomChart L.twist).conj b q = q) : b ∈ L.I q := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨d, e, he⟩ := L.preservesSplitting
  refine ⟨(geomEquiv L.group).symm b, ?_, (geomEquiv L.group).apply_symm_apply b⟩
  have aux := stable_of_preserved d.pinning e ((geomEquiv L.group).symm q) P.pair
  have hex : e.groupIso = L.twistClosure := he
  rw [hex] at aux
  apply aux P.preservesBorel P.preservesTorus
  · intro a ha
    apply (geomEquiv L.group).injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact (hb.2 _ ((show L.connectedPoints q ≤ L.J q from le_sup_left) ⟨_, ha, rfl⟩)).symm
  · rw [full_iff, MulEquiv.apply_symm_apply]
    exact hf

end SpecialCentre

/-- The stable centralizer and the centre of the auxiliary group satisfy the
four relations used for special pairs. -/
theorem specialCentre : SpecialCentreStatement.{u} := by
  rintro F _ _ L q ⟨P⟩
  refine ⟨SpecialCentre.stable_le_J L q P, ?_, L.centerJ_of_commute_I q ⟨P⟩,
    SpecialCentre.center_fixed_mem_I L q P⟩
  rintro _ ⟨t, ht, rfl⟩
  apply (SpecialCentre.full_iff L q t).mp
  rw [(full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).represents.2]
  exact stable_le_full L.reductiveClosure L.twistClosure _ _ ht

end Langlands.Stabilization.TwistedElliptic
