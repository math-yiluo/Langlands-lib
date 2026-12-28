import Langlands.Stabilization.TwistedElliptic.PreservedTori
import Langlands.Stabilization.TwistedElliptic.CriterionProduct
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsBorel
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.Group.RootBaseCoxeter
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate

/-! # The centralizer of the stable group inside the auxiliary group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Endoscopy.SimultaneousTransfer Centralizer
universe u
namespace PreservedPairCentre

set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)

/-- The sum of positive coroots gives an invariant regular cocharacter. -/
private theorem exists_regular [IsAffineHom G.X.hom] (p : SplitPinning G)
    (e : p.Iso p) : ∃ ν : cocharacterLattice p.torus,
    IsRegularCocharacter p.inclusion ν ∧
      (CommGroupScheme.groupHom ν ≫ p.inclusion) ≫ e.groupIso.hom =
        CommGroupScheme.groupHom ν ≫ p.inclusion := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let := p.isReduced
  let : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left p.rootDatum.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul p.rootDatum.toLinearMap r x)
  let : Module.IsTorsionFree ℤ (cocharacterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left p.rootDatum.flip.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul p.rootDatum.flip.toLinearMap r x)
  let ν := BasedBorelExponent.positiveCorootSum p.rootDatum p.base
  refine ⟨ν, ?_, ?_⟩
  · intro α hα
    rw [← p.isRootDatum.2.1] at hα
    obtain ⟨a, rfl⟩ := hα
    rw [← p.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero p.rootDatum p.base a
  · have he : cocharacterLattice.congr e.torusIso ν = ν := by
      change (cocharacterLattice.congr e.torusIso).toAddMonoidHom ν = ν
      unfold ν BasedBorelExponent.positiveCorootSum Langlands.IntegralWeylVector.positiveRootSum
      rw [map_sum (cocharacterLattice.congr e.torusIso).toAddMonoidHom]
      apply Finset.sum_equiv e.indexEquiv
      · intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Langlands.Group.RootBase.isPos_flip_iff, Langlands.Group.RootBase.isPos_flip_iff, e.isPos_iff]
      · intro i _
        exact e.coroot_eq i
    rw [e.cocharacter_comp, he]

private theorem conjugated_range {H K : GroupScheme S} {i : H ⟶ G} {j : K ⟶ G}
    (θ : G ≅ G) (q x : rationalPoints G) (a : H ≅ K)
    (hx : i ≫ (G.innerIso x).hom = a.hom ≫ j)
    (hi : SubgroupFunctor.range (i ≫ θ.hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ (adjointAt θ q).hom) = SubgroupFunctor.range j) :
    (q * rationalPoints.mapEquiv θ x) • SubgroupFunctor.range i =
      x • SubgroupFunctor.range i := by
  have h := congrArg (fun f => SubgroupFunctor.range (f ≫ (adjointAt θ q).hom)) hx
  rw [Category.assoc a.hom, SubgroupFunctor.range_iso_comp, hj, adjointAt,
    Iso.trans_hom, Category.assoc, ← Category.assoc (G.innerIso x).hom,
    innerIso_hom_comp, Category.assoc θ.hom, ← innerIso_mul_hom,
    ← Category.assoc, ← SubgroupFunctor.basePoint_smul_range, hi] at h
  refine h.trans ?_
  rw [SubgroupFunctor.basePoint_smul_range, hx, SubgroupFunctor.range_iso_comp]

private theorem pair_centralizes [IsAlgClosed k] (hG : IsConnectedReductive G)
    {B : GroupScheme S} {T : CommGroupScheme S} {i : B ⟶ G} {j : T.toGrp ⟶ G}
    (h : IsBorelPair i j) (x y : rationalPoints G)
    (hb : y • SubgroupFunctor.range i = x • SubgroupFunctor.range i)
    (ht : y • SubgroupFunctor.range j = x • SubgroupFunctor.range j) :
    j ≫ (G.innerIso (x⁻¹ * y)).hom = j := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  have : IsClosedImmersion j.hom.hom.left := h.2.1.2.1
  have hjb : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    obtain ⟨f, hf⟩ := h.2.2
    rw [← hf]
    exact EndoscopicTorus.range_comp_le f i
  apply (mem_centralizerPoints j).mp
  apply (weylBorelSimplyTransitive k G T j h.2.1 B i h.1 hjb).2.2
  · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
      ht, inv_smul_smul]
  · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul, hb, inv_smul_smul]

private theorem fixed_implies_neutral [CharZero k]
    (hG : IsConnectedReductive G) (θ : G ≅ G) (q : rationalPoints G)
    (χ : (Gm S).toGrp ⟶ G) (hχ : χ ≫ (adjointAt θ q).hom = χ)
    (z : rationalPoints (Gm S).toGrp) :
    z ≫ χ.hom.hom ∈ neutralPoints (full hG θ q).hom := by
  let C := full hG θ q
  have := C.closed.mono_overHom
  have : ConnectedSpace (Gm S).X.left := (show IsSplitTorus (Gm S).toGrp from isSplitTorus_gm).connectedSpace
  obtain ⟨f, hf⟩ := EndoscopicTorus.exists_lift_of_range_le C.hom χ (by
    rw [C.represents.2]
    intro U a ha
    obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp ha
    change (w ≫ χ.hom.hom) ≫ (adjointAt θ q).hom.hom.hom = w ≫ χ.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hχ])
  refine ⟨z ≫ (IdentityComponent.factor C.group f).hom.hom, ?_⟩
  rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    IdentityComponent.factor_identityComponentι_assoc, hf]

private theorem centralizes_fixed [IsAlgClosed k] [CharZero k]
    (hG : IsConnectedReductive G) (θ : G ≅ G) (q : rationalPoints G)
    (χ : (Gm S).toGrp ⟶ G) (hχ : χ ≫ (adjointAt θ q).hom = χ)
    (b : rationalPoints G) (hb : ∀ a ∈ neutralPoints (full hG θ q).hom, b * a = a * b) :
    b ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
  have := hG.isAffineHom
  have : Smooth (Gm S).X.hom := (show IsSplitTorus (Gm S).toGrp from isSplitTorus_gm).smooth
  have : IsReduced (Gm S).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ (Gm S).X.hom
  apply Dynamic.mem_centralizer_of_comp_innerIso_hom_eq
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    hb _ (fixed_implies_neutral hG θ q χ hχ z), mul_inv_cancel_right]

private theorem inner_fixed (θ : G ≅ G) (q x : rationalPoints G)
    (χ : (Gm S).toGrp ⟶ G) (hχ : χ ≫ θ.hom = χ)
    (h : χ ≫ (G.innerIso (x⁻¹ * (q * rationalPoints.mapEquiv θ x))).hom = χ) :
    (χ ≫ (G.innerIso x).hom) ≫ (adjointAt θ q).hom = χ ≫ (G.innerIso x).hom := by
  rw [adjointAt, Iso.trans_hom, Category.assoc, ← Category.assoc (G.innerIso x).hom,
    innerIso_hom_comp, Category.assoc θ.hom, ← innerIso_mul_hom, ← Category.assoc, hχ]
  have h' := congrArg (fun f => f ≫ (G.innerIso x).hom) h
  rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left] at h'
  exact h'

set_option maxHeartbeats 600000 in
private theorem mem_preserved_torus [IsAlgClosed k] [CharZero k]
    [IsAffineHom G.X.hom] (p : SplitPinning G) (e : p.Iso p)
    (q : rationalPoints G) {B : GroupScheme S} {T : CommGroupScheme S}
    {i : B ⟶ G} {j : T.toGrp ⟶ G} (h : IsBorelPair i j)
    (hi : SubgroupFunctor.range (i ≫ (adjointAt e.groupIso q).hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ (adjointAt e.groupIso q).hom) = SubgroupFunctor.range j)
    (b : rationalPoints G) (hb : ∀ a ∈ neutralPoints (full p.isConnectedReductive e.groupIso q).hom,
      b * a = a * b) : b ∈ (rationalPoints.map j).range := by
  let hG := p.isConnectedReductive
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨x, φ, ψ, hx, ht⟩ := borelPairConjugacy k G _ _ _ _ _ _ i j p.isBorelPair_negativeBorelHom h
  have hb' := conjugated_range e.groupIso q x φ hx e.range_negativeBorelHom_comp hi
  have ht' := conjugated_range e.groupIso q x (CommGroupScheme.groupIso ψ) ht (by
    rw [e.square]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso e.torusIso) _) hj
  have hd := pair_centralizes hG p.isBorelPair_negativeBorelHom _ _ hb' ht'
  obtain ⟨ν, hν, he⟩ := exists_regular p e
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hf := inner_fixed e.groupIso q x χ he (by rw [show χ = _ from rfl, Category.assoc, hd])
  have hc := centralizes_fixed hG e.groupIso q _ hf b hb
  have ha : x⁻¹ * b * x ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [Dynamic.centralizer_eq_comap_of_iso χ (G.innerIso x), SubgroupFunctor.mem_comap,
      comp_innerIso_hom, constantPoint_self, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
    exact hc
  have hZ : Dynamic.centralizer χ = SubgroupFunctor.range p.inclusion :=
    (genericCentralizer k G hG p.torus p.inclusion
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) ν hν).trans
      (maximalTorusCentralizer k G hG p.torus p.inclusion p.isMaximalTorus)
  change b ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _))
  change p.inclusion ≫ (G.innerIso x).hom = (CommGroupScheme.groupIso ψ).hom ≫ j at ht
  rw [← SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso ψ) j, ← ht,
    ← SubgroupFunctor.basePoint_smul_range, SubgroupFunctor.mem_basePoint_smul, constantPoint_self,
    ← hZ]
  exact ha

end PreservedPairCentre

open PreservedPairCentre

/-- Centralizing the stable centralizer forces an element of the auxiliary group
into its centre. The connected centralizer contains a regular cocharacter
of the preserved torus. -/
theorem QuasiSplitChart.centerJ_of_commute_I {F : Type u} [Field F] [CharZero F]
    (L : QuasiSplitChart F) (q : Geom L.group) (h : Nonempty (L.PreservedPair q))
    (b : Geom L.group) (hb : b ∈ L.J q) (hc : ∀ t ∈ L.I q, b * t = t * b) :
    b ∈ L.centerJ q := by
  obtain ⟨P⟩ := h
  have hn : L.connectedPoints q ≤ L.I q := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (stableCentralizer L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm q)).2.2.2.2.2.1 hy, rfl⟩
  have ht : b ∈ L.pairTorus q P := by
    let := L.quasiSplit.isConnectedReductive.isAffineHom
    let := L.reductiveClosure.isAffineHom
    obtain ⟨d, e, he⟩ := L.preservesSplitting
    refine ⟨(geomEquiv L.group).symm b, ?_, (geomEquiv L.group).apply_symm_apply b⟩
    have hex : e.groupIso = L.twistClosure := he
    have aux := mem_preserved_torus d.pinning e ((geomEquiv L.group).symm q) P.pair
    rw [hex] at aux
    apply aux P.preservesBorel P.preservesTorus
    intro a ha
    apply (geomEquiv L.group).injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hc _ (hn ⟨a, ha, rfl⟩)
  have hj : L.J q ≤ Subgroup.centralizer ({b} : Set (Geom L.group)) := by
    rw [L.J_eq q P]
    apply sup_le
    · intro x hx
      exact Subgroup.mem_centralizer_singleton_iff.mpr (hc x (hn hx)).symm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := ht
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      simp only [← map_mul, mul_comm s t]
  exact ⟨hb, fun x hx => Subgroup.mem_centralizer_singleton_iff.mp (hj hx)⟩

end Langlands.Stabilization.TwistedElliptic
