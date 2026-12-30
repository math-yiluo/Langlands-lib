import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof
import Langlands.Stabilization.TwistedElliptic.Prenorm
import Langlands.GroupScheme.Cartan.LieInduction
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Cocharacters and tangent vectors in the neutral fixed subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylRestriction

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Fixed

variable {k : Type u} [Field k] {G H C : GroupScheme (Spec (CommRingCat.of k))}
  [Smooth C.X.hom] [IsAffineHom C.X.hom] {i : C ⟶ G} {a : G ⟶ G}

private theorem lift (hr : (endomorphismFixedSubgroup a).IsRepresentedBy i)
    (v : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (hv : v ≫ a = v) :
    ∃ w : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C,
      w ≫ identityComponentι C ≫ i = v := by
  have hle := (range_le_endomorphismFixedSubgroup_iff a v).mpr hv
  obtain ⟨w, hw, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C
    isSplitTorus_gm (hr.liftOfLE _ hle)
  exact ⟨w, by rw [← Category.assoc, hw, hr.liftOfLE_comp]⟩

private theorem tangent [IsAffineHom G.X.hom]
    (hr : (endomorphismFixedSubgroup a).IsRepresentedBy i)
    (X : Additive (lieKernel G (CommRingCat.of k)))
    (h : Lie.targetMapLinear a (CommRingCat.of k) X = X) :
    X.toMul.val ∈ (SubgroupFunctor.range (identityComponentι C ≫ i)).carrier _ := by
  have hx : X ∈ (endomorphismFixedSubgroup a).lie k := by
    rw [SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
    exact congrArg (fun Y : Additive (lieKernel G (CommRingCat.of k)) => Y.toMul.val) h
  rw [hr.lie_eq_range_identityComponent k] at hx
  obtain ⟨Y, rfl⟩ := hx
  exact SubgroupFunctor.mem_range.mpr ⟨Y.toMul.val, rfl⟩

end Fixed

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}

set_option maxHeartbeats 1800000 in
/-- The neutral fixed group is reductive. It captures fixed cocharacters before
 and after scalar extension, and all geometric fixed tangent vectors. -/
theorem neutral (P : L.PreservedPair 1) :
    letI := L.reductiveClosure.isAffineHom
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (j : H ⟶ L.group),
      IsConnectedReductive H ∧ IsClosedSubgroup j ∧ j ≫ L.twist.hom = j ∧
      (∀ v : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ L.group, v ≫ L.twist.hom = v →
        ∃ w, w ≫ j = v) ∧
      (∀ v : (Gm (Spec (CommRingCat.of (AlgebraicClosure F)))).toGrp ⟶ overClosure L.group,
        v ≫ L.twistClosure.hom = v →
        ∃ w, w ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map j = v) ∧
      (∀ X : Additive (lieKernel (overClosure L.group) (CommRingCat.of (AlgebraicClosure F))),
        Lie.targetMapLinear L.twistClosure.hom (CommRingCat.of (AlgebraicClosure F)) X = X →
        X.toMul.val ∈ (SubgroupFunctor.range
          ((GroupScheme.baseChange (toAlgebraicClosure F)).map j)).carrier _) := by
  let hG := L.quasiSplit.isConnectedReductive
  let C := full hG L.twist 1
  let j := identityComponentι C.group ≫ C.hom
  let bc := GroupScheme.baseChange (toAlgebraicClosure F)
  have := L.reductiveClosure.isAffineHom
  have ha : (adjointAt L.twist 1).hom = L.twist.hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  have hp : (L.actionAt 1).hom = L.twistClosure.hom := by
    rw [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
      Category.comp_id]
  have hq : IsQuasiSemisimple L.twist 1 := by
    refine ⟨_, _, P.b, P.t, P.pair, ?_, ?_⟩
    · rw [ha]
      have h := P.preservesBorel
      rw [hp] at h
      exact h
    · rw [ha]
      have h := P.preservesTorus
      rw [hp] at h
      exact h
  have hr : (endomorphismFixedSubgroup L.twist.hom).IsRepresentedBy C.hom := by
    rw [← ha]
    exact C.represents
  have hr' : (endomorphismFixedSubgroup L.twistClosure.hom).IsRepresentedBy (bc.map C.hom) := by
    change (endomorphismFixedSubgroup (bc.map L.twist.hom)).IsRepresentedBy _
    rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact hr.baseChange _
  let d := IdentityComponent.baseChangeIso C.group (algebraMap F (AlgebraicClosure F))
  have he : bc.map j = d.hom ≫ identityComponentι (bc.obj C.group) ≫ bc.map C.hom := by
    rw [← Category.assoc, IdentityComponent.baseChangeIso_hom_identityComponentι]
    exact bc.map_comp _ _
  refine ⟨_, j, neutralReductive hG L.twist 1 hq,
    (IdentityComponent.isClosedSubgroup_identityComponentι C.group).comp C.closed, ?_,
    lift hr, ?_, ?_⟩
  · have hf : C.hom ≫ L.twist.hom = C.hom :=
      (range_le_endomorphismFixedSubgroup_iff _ _).mp hr.2.le
    unfold j
    rw [Category.assoc, hf]
  · intro v hv
    obtain ⟨w, hw⟩ := lift hr' v hv
    refine ⟨w ≫ d.inv, ?_⟩
    rw [he, Category.assoc, Iso.inv_hom_id_assoc, hw]
  · intro X hx
    rw [he, SubgroupFunctor.range_iso_comp]
    exact tangent hr' X hx

end Langlands.Stabilization.TwistedElliptic.WeylRestriction
