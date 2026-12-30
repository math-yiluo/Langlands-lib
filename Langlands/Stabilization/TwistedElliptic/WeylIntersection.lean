import Langlands.Stabilization.TwistedElliptic.WeylRestriction
import Langlands.GroupScheme.Absolute.GeometricBorelDescent
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.CommutativeSubgroupIntersection
import Langlands.GroupScheme.SubgroupFunctor.IntersectionNormalizer
import Langlands.GroupScheme.Reductive.RelativeCentralProductParabolicInverse
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Dynamic.SemidirectBaseChange

/-! # Descending the Borel subgroup and maximal torus obtained by restriction -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.WeylRestriction

open GroupScheme Dynamic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {j : H ⟶ G}

set_option maxHeartbeats 1000000 in
/-- A rational cocharacter whose ambient geometric centralizer is a torus
 determines a rational geometric Borel in the subgroup. -/
theorem quasiSplit (hH : IsConnectedReductive H) (hj : IsClosedSubgroup j)
    (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    {S : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure k)))}
    (s : S.toGrp ⟶ (GroupScheme.baseChange (toAlgebraicClosure k)).obj G)
    (hz : centralizer (baseChangeCocharacter (toAlgebraicClosure k) (z ≫ j)) =
      SubgroupFunctor.range s) : IsQuasiSplit H := by
  have := hH.isAffineHom
  let b := toAlgebraicClosure k
  have hK := hH.baseChange_fieldPoint b
  have := hK.isAffineHom
  rw [Dynamic.baseChangeCocharacter_comp] at hz
  obtain ⟨T', t, ht, hr⟩ := preimage hK (hj.baseChange b) _ s hz
  have hc : centralizer (baseChangeCocharacter b z) = SubgroupFunctor.range t := by
    rw [hr, centralizer_eq_comap_of_isClosedSubgroup _ _ (hj.baseChange b), hz]
  have hb := (pair hK ht _ hc).1
  have hp := Affine.isClosedSubgroup_parabolicHom z
  refine ⟨hH, _, Affine.parabolicHom z,
    isGeometricBorelSubgroup_of_baseChange_toAlgebraicClosure ?_ hp⟩
  exact hb.of_range_eq (hp.baseChange b) ((Affine.isRepresentedBy_parabolicHom _).2.trans
    (isRepresentedBy_parabolic_baseChange b (Affine.isRepresentedBy_parabolicHom z)).2.symm)

set_option maxHeartbeats 2200000 in
/-- The preimage of a rational closed torus is a maximal torus if the
 geometric torus is the centralizer of a cocharacter of the subgroup. -/
theorem intersection (hH : IsConnectedReductive H) (hj : IsClosedSubgroup j)
    {t : T.toGrp ⟶ G} (ht : IsClosedSubgroup t)
    (v : (Gm (Spec (CommRingCat.of (AlgebraicClosure k)))).toGrp ⟶
      (GroupScheme.baseChange (toAlgebraicClosure k)).obj H)
    (hv : centralizer (v ≫ (GroupScheme.baseChange (toAlgebraicClosure k)).map j) =
      SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure k)).map t)) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ H),
      IsMaximalTorus s ∧ SubgroupFunctor.range s = (SubgroupFunctor.range t).comap j := by
  have := hj.mono_overHom
  let S := commutativeSubgroupIntersection t j
  let s : S.toGrp ⟶ H := commutativeSubgroupIntersectionSnd t j
  have hs := isClosedSubgroup_commutativeSubgroupIntersectionSnd t j ht
  have he : SubgroupFunctor.range s = (SubgroupFunctor.range t).comap j := by
    apply SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf
    unfold s
    rw [← commutativeSubgroupIntersection_condition, range_commutativeSubgroupIntersection]
    exact SubgroupFunctor.ext (fun _ => inf_comm _ _)
  refine ⟨S, s, IsMaximalTorus.of_baseChange (K := AlgebraicClosure k) hs ?_, he⟩
  let b := toAlgebraicClosure k
  let bc := GroupScheme.baseChange b
  obtain ⟨S', s', hs', he'⟩ := preimage (T := (CommGroupScheme.baseChange b).obj T)
    (hH.baseChange_fieldPoint b) (hj.baseChange b) v
    (bc.map t) hv
  have hr : (SubgroupFunctor.range s').IsRepresentedBy (bc.map s) := by
    refine ⟨(hs.baseChange b).mono_overHom, ?_⟩
    unfold bc
    rw [SubgroupFunctor.range_baseChangeHom b s, he, SubgroupFunctor.baseChange_comap, he',
      SubgroupFunctor.range_baseChangeHom]
  have hr' : (SubgroupFunctor.range s').IsRepresentedBy s' := ⟨hs'.2.1.mono_overHom, rfl⟩
  have hm := hs'.iso_comp (T' := (CommGroupScheme.baseChange b).obj S)
    (hr.isoOfIsRepresentedBy hr')
  rw [hr.isoOfIsRepresentedBy_hom_comp hr'] at hm
  exact hm

end Langlands.Stabilization.TwistedElliptic.WeylRestriction
