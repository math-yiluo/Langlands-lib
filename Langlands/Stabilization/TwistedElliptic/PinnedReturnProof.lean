import Langlands.Stabilization.TwistedElliptic.SignedRootAlignment
import Langlands.Stabilization.TwistedElliptic.SignedRootReturn
import Langlands.GroupScheme.Reductive.TorusTransportPinning

/-! # Return signs at an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Endoscopy.SimultaneousTransfer GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000

namespace SignedRoot

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} (θ : p.Iso p)
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
  (v : G ≅ G) (e : p.torus ≅ S)
  (he : p.inclusion ≫ v.hom = CommGroupScheme.groupHom e.hom ≫ i)
  (hv : v.hom ≫ θ.groupIso.hom = θ.groupIso.hom ≫ v.hom)

local instance : Fintype p.rootIndex := Fintype.ofFinite _

private theorem iso_of_range (hi : IsClosedSubgroup i)
    (h : SubgroupFunctor.range (p.inclusion ≫ v.hom) = SubgroupFunctor.range i) :
    ∃ t : p.torus ≅ S, p.inclusion ≫ v.hom = CommGroupScheme.groupHom t.hom ≫ i := by
  have h₁ : (SubgroupFunctor.range i).IsRepresentedBy (p.inclusion ≫ v.hom) :=
    ⟨(p.isMaximalTorus.2.1.comp_iso v).mono_overHom, h⟩
  have h₂ : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  exact ⟨CommGroupScheme.isoOfGroupIso (h₁.isoOfIsRepresentedBy h₂),
    (h₁.isoOfIsRepresentedBy_hom_comp h₂).symm⟩

include he hv in
private theorem intertwines (hi : IsClosedSubgroup i) (β : S ≅ S)
    (hβ : i ≫ θ.groupIso.hom = CommGroupScheme.groupHom β.hom ≫ i) :
    e.hom ≫ β.hom = θ.torusIso.hom ≫ e.hom := by
  have : Mono i.hom.hom := hi.mono_overHom
  have : Mono i := (Grp.forget _).mono_of_mono_map (f := i) hi.mono_overHom
  have h := congrArg (fun a => p.inclusion ≫ a) hv
  change p.inclusion ≫ v.hom ≫ θ.groupIso.hom = p.inclusion ≫ θ.groupIso.hom ≫ v.hom at h
  rw [← Category.assoc, he, Category.assoc, hβ, ← Category.assoc p.inclusion, θ.square,
    Category.assoc, he, ← Category.assoc, ← Category.assoc] at h
  exact Additive.ofMul.injective ((cancel_mono i).mp h)

private theorem long_iff (d : RootOrbit.Twist (torusTransportRootDatum e p.rootDatum))
    (hσ : d.σ = θ.indexEquiv) (b : p.rootIndex) : d.long b ↔ (pinnedTwist θ).long b := by
  have hσ' : d.σ = (pinnedTwist θ).σ := hσ
  have hper (a : p.rootIndex) : d.per a = (pinnedTwist θ).per a := by
    rw [RootOrbit.Twist.per, hσ']; rfl
  have hs (a : p.rootIndex) : d.S a = (pinnedTwist θ).S a := by
    rw [d.S_eq, (pinnedTwist θ).S_eq, hper, hσ']
    simp only [torusTransportRootDatum_pairing_indices]
  unfold RootOrbit.Twist.long
  refine exists_congr fun a => ?_
  rw [hs]
  refine and_congr_right fun ha => ?_
  have hc : d.c a = (pinnedTwist θ).c a := by
    apply (torusTransportRootDatum e p.rootDatum).root.injective
    rw [d.root_c a ((hs a).trans ha), hper, hσ']
    simp only [torusTransportRootDatum_root, (pinnedTwist θ).root_c a ha, map_add]
  rw [hc, hσ']

include he hv in
open Classical in
private theorem transported_sign [CharZero k]
    (d : RootOrbit.Twist (torusTransportRootDatum e p.rootDatum)) (hσ : d.σ = θ.indexEquiv)
    (b : p.rootIndex) {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace i ((torusTransportRootDatum e p.rootDatum).root b)) :
    (Lie.targetMapLinear θ.groupIso.hom k ^ d.per b) x =
      (if d.long b then (-1 : k) else 1) • x := by
  have hle : weightSpace i ((torusTransportRootDatum e p.rootDatum).root b) ≤
      weightSpace (p.inclusion ≫ v.hom) (p.rootDatum.root b) := by
    rw [he]
    refine le_trans ?_ (iSup_weightSpace_le_weightSpace_comp e.hom i _)
    exact le_iSup₂_of_le _ (by rw [torusTransportRootDatum_root, characterLattice.congr_apply,
      Iso.hom_inv_id_assoc]) le_rfl
  have hy := lieKernelHomLinear_mem_weightSpace v.inv _ _ (hle hx)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hy
  have hper : d.per b = (pinnedTwist θ).per b := by rw [RootOrbit.Twist.per, hσ]; rfl
  have hcomm : θ.groupIso.hom ≫ v.inv = v.inv ≫ θ.groupIso.hom := by
    rw [← cancel_mono v.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, ← hv, Iso.inv_hom_id_assoc]
  apply Lie.targetMapLinear_injective v.inv k
  rw [← commute_pow _ _ hcomm, map_smul, hper, long_iff θ e d hσ]
  exact pinned_sign θ b _ hy

end SignedRoot

open SignedRoot

/-- The geometric twist has the prescribed first return on each ambient root line. -/
theorem pinnedReturn : PinnedReturnStatement.{u} := by
  classical
  intro F _ _ L T
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have := L.reductiveClosure.isAffineHom
  obtain ⟨P, hP⟩ := T.admissible.2
  obtain ⟨D, θ, hθ⟩ := L.preservesSplitting
  let p := D.pinning
  have hb := P.preservesBorel
  have ht := P.preservesTorus
  simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
    Category.comp_id] at hb ht
  obtain ⟨v, hvt, hv⟩ := fixed_alignment p θ P.pair
    (by rw [hθ]; exact hb) (by rw [hθ]; exact ht)
  obtain ⟨e, he⟩ := iso_of_range (p := p) v T.geom_maximal.2.1 (hvt.trans hP.symm)
  have heβ := intertwines θ v e he hv T.geom_maximal.2.1 T.twistGeom (by
    rw [hθ]; exact T.tbar_twist)
  have heβ' : e.inv ≫ θ.torusIso.inv = T.twistGeom.inv ≫ e.inv := by
    rw [← cancel_mono θ.torusIso.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, ← cancel_mono e.hom, Category.assoc, Category.assoc, ← heβ,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Iso.inv_hom_id]
  let Q := torusTransportRootDatum e p.rootDatum
  have hQ : IsRootDatumOf T.geomT Q := p.isRootDatum.torusTransport e v he
  have : p.rootDatum.IsReduced := p.isReduced
  let : Fintype p.rootIndex := Fintype.ofFinite _
  have hpairs : pairs L.quasiSplit.isConnectedReductive T.R.t =
      Set.range (fun a => (Q.root a, Q.coroot a)) := by
    ext r
    constructor
    · rintro ⟨J, _, R, hR, a, rfl⟩
      obtain ⟨f, hf, hf'⟩ := rootDatumUniqueness (AlgebraicClosure F) _ L.reductiveClosure
        (GeometricRoot.geometric T.R.T) T.geom_split _ T.geom_maximal p.rootIndex J Q R hQ hR
      refine ⟨f.symm a, ?_⟩
      have h₁ := congrFun hf (f.symm a)
      have h₂ := congrFun hf' (f.symm a)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h₁ h₂
      change (Q.root _, Q.coroot _) = _
      rw [← h₁, ← h₂]
    · rintro ⟨a, rfl⟩
      exact ⟨p.rootIndex, inferInstance, Q, hQ, a, rfl⟩
  have hr (a : p.rootIndex) : Q.root (θ.indexEquiv a) = T.twistGeom.inv ≫ Q.root a := by
    simp only [Q, torusTransportRootDatum_root, characterLattice.congr_apply]
    have h : θ.torusIso.inv ≫ p.rootDatum.root a = p.rootDatum.root (θ.indexEquiv a) := θ.root_eq a
    rw [← h, ← Category.assoc, heβ', Category.assoc]
  have hc (a : p.rootIndex) : Q.coroot (θ.indexEquiv a) = Q.coroot a ≫ T.twistGeom.hom := by
    simp only [Q, torusTransportRootDatum_coroot, cocharacterLattice.congr_apply]
    have h : p.rootDatum.coroot a ≫ θ.torusIso.hom = p.rootDatum.coroot (θ.indexEquiv a) := θ.coroot_eq a
    rw [← h, Category.assoc, Category.assoc, heβ]
  obtain ⟨ν, hreg, hν⟩ := T.exists_regular_twist
  let d : T.Geom := ⟨p.rootIndex, inferInstance, Q, hQ, torusTransportRootDatum_isReduced _ _,
    hpairs, θ.indexEquiv, hr, hc, ν, hreg, hν⟩
  refine ⟨d, ?_⟩
  intro b x hx
  have hy := transported_sign θ v e he hv d.twist rfl b hx
  rw [hθ] at hy
  exact hy

end Langlands.Stabilization.TwistedElliptic
