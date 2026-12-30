import Langlands.Stabilization.TwistedElliptic.PinnedNeutralQuasiSplit
import Langlands.Stabilization.TwistedElliptic.PinnedCorootDescentProof
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport

/-! # A regular cocharacter in the neutral fixed group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

namespace PinnedNeutral

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]
local notation "S" => Spec (CommRingCat.of F)
local notation "K" => AlgebraicClosure F
local notation "b" => toAlgebraicClosure F

private theorem torus_of_geometric_inclusion {Z G : GroupScheme S}
    (hZ : IsConnectedReductive Z) (i : Z ⟶ G) (hi : IsClosedSubgroup i)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (t : T.toGrp ⟶ overClosure G)
    (ht : IsClosedSubgroup t)
    (hle : SubgroupFunctor.range ((GroupScheme.baseChange b).map i) ≤
      SubgroupFunctor.range t) : IsTorus Z := by
  let f := (GroupScheme.baseChange b).map i
  have hf : Mono f.hom.hom := (hi.baseChange b).mono_overHom
  have hrep : (SubgroupFunctor.range t).IsRepresentedBy t := ⟨ht.mono_overHom, rfl⟩
  let j := hrep.factorHom f hle
  have hj : j ≫ t = f := hrep.factorHom_comp _ _
  let : Mono j.hom.hom := mono_of_mono_fac (congrArg (fun g => g.hom.hom) hj)
  have hsol : IsSolvableGroupScheme T.toGrp := isSolvableGroupScheme_of_commutative
  have htor := (hZ.baseChange_fieldPoint b).isTorus_of_isSolvableGroupScheme (hsol.of_mono j)
  exact ⟨K, inferInstance, inferInstance, htor.isRelativeTorus.isSplitTorus_of_isAlgClosed⟩

theorem quasiSplit_of_regular {H G : GroupScheme S} (hH : IsConnectedReductive H)
    (j : H ⟶ G) (hj : IsClosedSubgroup j)
    (χ : (Gm S).toGrp ⟶ H) {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (t : T.toGrp ⟶ overClosure G) (ht : IsClosedSubgroup t)
    (hχ : Dynamic.centralizer (Dynamic.baseChangeCocharacter b (χ ≫ j)) =
      SubgroupFunctor.range t) : IsQuasiSplit H := by
  let := hH.isAffineHom
  obtain ⟨Z, z, hz, hc⟩ :=
    fieldCentralizerRepresentability F (Gm S) H isSplitTorus_gm.isAffineHom χ
  apply isSplitTorus_gm.isQuasiSplit_of_torusCentralizer hH χ z hz
  rw [torusCentralizer_gm_eq_dynamicCentralizer] at hz
  have hZ := dynamicCentralizerReductive F H hH χ Z z hc hz
  apply torus_of_geometric_inclusion hZ (z ≫ j) (hc.comp hj) t ht
  rw [← hχ, Dynamic.centralizer_baseChange, SubgroupFunctor.range_baseChangeHom]
  apply SubgroupFunctor.baseChange_mono
  intro A x hx
  obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hw : w ≫ z.hom.hom ∈ (Dynamic.centralizer χ).carrier A := by
    rw [← hz.2]
    exact SubgroupFunctor.mem_range.mpr ⟨w, rfl⟩
  have hh := Dynamic.centralizer_le_comap χ j A hw
  rw [SubgroupFunctor.mem_comap, Category.assoc] at hh
  rw [Grp.comp_hom_hom]
  exact hh

variable [CharZero F]

set_option maxHeartbeats 800000 in
theorem regular (L : QuasiSplitChart F) :
    IsQuasiSemisimple L.twist 1 ∧
      ∃ (χ : (Gm S).toGrp ⟶ L.group)
        (T : CommGroupScheme (Spec (CommRingCat.of K))) (t : T.toGrp ⟶ overClosure L.group),
        χ ≫ L.twist.hom = χ ∧ IsMaximalTorus t ∧
          Dynamic.centralizer (Dynamic.baseChangeCocharacter b χ) = SubgroupFunctor.range t := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨D, e, he⟩ := L.preservesSplitting
  have he' : e.groupIso.hom = (GroupScheme.baseChange b).map L.twist.hom :=
    congrArg Iso.hom he
  have ha : (adjointAt L.twist 1).hom = L.twist.hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  constructor
  · refine ⟨_, _, _, _, D.pinning.isBorelPair_negativeBorelHom, ?_, ?_⟩
    · rw [ha, ← he']
      exact e.range_negativeBorelHom_comp
    · rw [ha, ← he', e.square]
      exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso e.torusIso) _
  obtain ⟨nu, hnu⟩ := pinnedCorootDescent D
  let χ := CommGroupScheme.groupHom nu ≫ D.inclusion
  have hχ : Dynamic.baseChangeCocharacter b χ = D.pinning.positiveCorootGm := by
    change Dynamic.baseChangeCocharacter (algebraBaseMap F K) _ = _
    rw [show χ = _ from rfl, Dynamic.baseChangeCocharacter_comp,
      ← cocharacterLattice.groupHom_baseChange_dynamic, hnu,
      SplitPinning.positiveCorootGm, D.inclusion_eq, ← Category.assoc]
    rfl
  refine ⟨χ, _, D.pinning.inclusion, ?_, D.pinning.isMaximalTorus, ?_⟩
  · apply GaloisCocharacterDescent.baseChangeCocharacter_injective F K L.group
    change Dynamic.baseChangeCocharacter b (χ ≫ L.twist.hom) = Dynamic.baseChangeCocharacter b χ
    rw [Dynamic.baseChangeCocharacter_comp, hχ, ← he']
    exact e.positiveCorootGm_comp
  · rw [hχ]
    exact (genericCentralizer K _ L.reductiveClosure _ D.pinning.inclusion
      (D.pinning.isMaximalTorus.isMaximalSplitTorus D.pinning.isSplitTorus)
      D.pinning.positiveCorootSum D.pinning.isGenericCocharacter_positiveCorootSum).trans
        (maximalTorusCentralizer K _ L.reductiveClosure _ D.pinning.inclusion
          D.pinning.isMaximalTorus)

end PinnedNeutral

theorem pinnedNeutralQuasiSplit : PinnedNeutralQuasiSplitStatement.{u} := by
  intro F _ _ L
  obtain ⟨hss, χ, T, t, hf, ht, hχ⟩ := PinnedNeutral.regular L
  let hG := L.quasiSplit.isConnectedReductive
  let C := full hG L.twist 1
  let j := identityComponentι C.group ≫ C.hom
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι _).comp C.closed
  have hf' : χ ≫ (adjointAt L.twist 1).hom = χ := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id, hf]
  have hle := (range_le_endomorphismFixedSubgroup_iff _ χ).mpr hf'
  obtain ⟨w, hw, _⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C.group
    isSplitTorus_gm (C.represents.liftOfLE _ hle)
  apply PinnedNeutral.quasiSplit_of_regular (neutralReductive hG L.twist 1 hss) j hj w t ht.2.1
  dsimp only [j]
  rw [← Category.assoc, hw, C.represents.liftOfLE_comp]
  exact hχ

end Langlands.Stabilization.TwistedElliptic
