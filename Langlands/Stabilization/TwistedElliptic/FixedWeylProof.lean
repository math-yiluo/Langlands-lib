import Langlands.Stabilization.TwistedElliptic.FixedWeyl
import Langlands.Stabilization.TwistedElliptic.WeylNeutral
import Langlands.Stabilization.TwistedElliptic.WeylPositive
import Langlands.Stabilization.TwistedElliptic.WeylIntersection
import Langlands.Stabilization.TwistedElliptic.WeylCarries
import Langlands.Stabilization.TwistedElliptic.PinnedNormalizerProof
import Langlands.GroupScheme.QuasiSemisimpleFixedProof

/-! # Realization of the endoscopic Weyl action by the neutral fixed subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylRestriction

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

private theorem regular (P : L.PreservedPair 1) :
    ∃ v : (Gm (Spec (CommRingCat.of (AlgebraicClosure F)))).toGrp ⟶ overClosure L.group,
      v ≫ L.twistClosure.hom = v ∧ Dynamic.centralizer v = SubgroupFunctor.range P.t := by
  have hb := P.preservesBorel
  have ht := P.preservesTorus
  simp only [QuasiSplitChart.actionAt, adjointAt, Iso.trans_hom, map_one, innerIso_one_hom,
    Category.comp_id] at hb ht
  exact QuasiSemisimpleFixed.exists_fixed_cocharacter L.reductiveClosure L.twistClosure
    P.b P.t P.pair hb ht

end WeylRestriction

open WeylRestriction in
set_option maxHeartbeats 2600000 in
/-- The neutral fixed group is quasi-split, its intersection with the admissible
 torus is maximal, and its geometric points realize the Weyl action. -/
theorem fixedWeyl : FixedWeylStatement.{u} := by
  intro F _ _ L S hS
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have := L.reductiveClosure.isAffineHom
  let b := toAlgebraicClosure F
  let bc := GroupScheme.baseChange b
  obtain ⟨P, hP⟩ := S.admissible.2
  obtain ⟨H, j, hH, hj, he, hF, hK, hX⟩ := WeylRestriction.neutral P
  obtain ⟨D, e, he'⟩ := L.preservesSplitting
  let p := D.pinning
  obtain ⟨z, hfix, hz⟩ := positive D e L.twist he'
  obtain ⟨z', hz'⟩ := hF z hfix
  have hz'' : Dynamic.baseChangeCocharacter b (z' ≫ j) = p.positiveCorootGm := by
    rw [hz']
    exact hz
  have hq := quasiSplit hH hj z' p.inclusion (by
    rw [hz'']
    exact centralizer_comp_eq_range_of_isRegular p.isConnectedReductive p.isSplitTorus
      p.inclusion p.isMaximalTorus p.positiveCorootSum p.isGenericCocharacter_positiveCorootSum)
  obtain ⟨v, hf, hv⟩ := regular P
  obtain ⟨v', hv'⟩ := hK v hf
  obtain ⟨T, t, ht, hpre⟩ := intersection hH hj S.admissible.1.2.1 v'
    (by rw [hv', hv, hP])
  refine ⟨H, j, hq, hj, he, T, t, ht, ?_, ?_⟩
  · intro y
    change (y ≫ j.hom.hom ∈ (SubgroupFunctor.range S.R.t).carrier _) ↔
      (y ∈ (SubgroupFunctor.range t).carrier _)
    rw [hpre, SubgroupFunctor.mem_comap]
  · intro r hr
    obtain ⟨x, hx⟩ := hr
    have hx' := fixed_conjugate hS hx v hf (hv.trans hP.symm)
    obtain ⟨w, hw⟩ := hK _ hx'
    have hLie : ∀ X : Additive (lieKernel (overClosure L.group) (CommRingCat.of (AlgebraicClosure F))),
        Lie.targetMapLinear e.groupIso.hom (CommRingCat.of (AlgebraicClosure F)) X = X →
        X.toMul.val ∈ (SubgroupFunctor.range (bc.map j)).carrier _ := by
      rw [he']
      exact hX
    rw [Dynamic.baseChangeCocharacter_comp] at hz''
    obtain ⟨y, hy⟩ := pinnedNormalizer p e (bc.map j) (hH.baseChange_fieldPoint b)
      (hj.baseChange b) hLie p.positiveCorootSum (dominant p) p.isGenericCocharacter_positiveCorootSum
      (Dynamic.baseChangeCocharacter b z') hz'' P.t P.pair.2.1 v' w (by rw [hv', hv])
      ((geomEquiv L.group).symm x) (by rw [hv', hw])
    refine ⟨geomEquiv H y, ?_⟩
    rw [← point]
    apply replace_point hx
    rw [hP]
    exact hy

end Langlands.Stabilization.TwistedElliptic
