import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSL
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Derived.GeneralLinearDerived
import Langlands.GroupScheme.Dynamic.AffineRepresentability

/-! # The upper triangular Borel of the geometric group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme GroupScheme.SpecialLinear.FinSucc
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable (K : Type) [Field K]
local notation "C" => CommRingCat.of K
local notation "T₀" => Over.mk (𝟙 (Spec C))

private theorem torusEntry_regular {A : Type} [CommRing A] (t : Aˣ) (i : Fin 4) :
    torusEntry (fun c : ULift (Fin 3) => t ^ regularCoord 3 c.down.castSucc) i =
      t ^ regularCoord 3 i := by
  unfold torusEntry
  simp only [← zpow_mul, mul_comm (regularCoord 3 _)]
  rw [prod_zpow_eq_zpow_sum]
  exact congrArg (fun z : ℤ => t ^ z) ((Equiv.ulift.sum_comp
    (fun c : Fin 3 => weightCoord 3 i c * regularCoord 3 c.castSucc)).trans
    (sum_weightCoord_mul_of_sum_eq_zero sum_regularCoord i))

private theorem regular_inclusion :
    (CommGroupScheme.groupHom (regularCochar 3 K) ≫ diagonalTorus 3 C) ≫
      SpecialLinear.inclusion (Fin 4) C =
    GeneralLinear.diagonalCocharacter (Fin 4) C (regularCoord 3) := by
  apply Grp.hom_ext
  apply (GeneralLinear.pointsEquiv (Fin 4) C (Gm (Spec C)).X).injective
  have hν : regularCochar 3 K = (splitTorus.cocharacterLatticeEquiv K (ULift (Fin 3))).symm
      (fun i => regularCoord 3 i.down.castSucc) := rfl
  change GeneralLinear.pointsEquiv _ _ _
    (((CommGroupScheme.groupHom (regularCochar 3 K)).hom.hom ≫ (diagonalTorus 3 C).hom.hom) ≫
      (SpecialLinear.inclusion (Fin 4) C).hom.hom) = _
  rw [SpecialLinear.pointsEquiv_inclusion, pointsEquiv_diagonalTorus, hν,
    ← Category.id_comp (CommGroupScheme.groupHom _).hom.hom,
    splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm,
    ← Category.id_comp (GeneralLinear.diagonalCocharacter _ _ _).hom.hom,
    GeneralLinear.pointsEquiv_diagonalCocharacter]
  apply Units.ext
  change (torusMatrix _).val = _
  rw [coe_torusMatrix, GeneralLinear.coe_diagonalUnits]
  simp only [torusEntry_regular]

/-- A Borel whose rational points are precisely the upper triangular matrices. -/
theorem upper_borel :
    ∃ (B : GroupScheme (Spec C)) (b : B ⟶ model K), IsBorelSubgroup b ∧
      ∀ x : rationalPoints (model K), x ∈ (SubgroupFunctor.range b).carrier T₀ ↔
        ∀ i j, j < i → coord x i j = 0 := by
  have := (model_reductive K).isAffineHom
  have : IsAffine (model K).X.left := isAffine_of_isAffineHom (model K).X.hom
  have hreg : IsRegularCocharacter (diagonalTorus 3 C) (regularCochar 3 K) := by
    intro α hα
    obtain ⟨i, j, hij, he⟩ := (mem_roots_iff α).mp hα
    have heq : α = rootChar 3 K i j :=
      (GeneralLinear.characterCoordEquiv (Fin 3) K).injective
        (he.trans (characterCoordEquiv_rootChar i j).symm)
    rw [heq, latticePairing_rootChar_regularCochar]
    omega
  let χ := CommGroupScheme.groupHom (regularCochar 3 K) ≫ diagonalTorus 3 C
  have hr := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  refine ⟨_, _, (regularCocharacterBorel K _ (model_reductive K) _ _
    (isSplitTorus_diagonalTorus 3 K) (isMaximalTorus_diagonalTorus 3 K)).1 _ hreg _ _
      (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) hr, ?_⟩
  intro x
  rw [hr.2, Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ _
    (SpecialLinear.isClosedSubgroup_inclusion (Fin 4) C), show χ ≫
      SpecialLinear.inclusion (Fin 4) C = _ from regular_inclusion K,
    GeneralLinear.parabolic_diagonalCocharacter]
  change (x ≫ (SpecialLinear.inclusion (Fin 4) C).hom.hom) ∈
    (GeneralLinear.blockParabolic (Fin 4) C (regularCoord 3)).carrier T₀ ↔ _
  rw [GeneralLinear.mem_blockParabolic, SpecialLinear.pointsEquiv_inclusion]
  have he : StrictAnti (regularCoord 3) := by
    intro i j hij
    simp only [regularCoord]
    omega
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [he.lt_iff_gt]
  apply imp_congr_right
  intro _
  change SpecialLinear.pointsEquiv (Fin 4) C T₀ x i j = 0 ↔
    (Scheme.ΓSpecIso C).hom (SpecialLinear.pointsEquiv (Fin 4) C T₀ x i j) = 0
  rw [← map_zero (Scheme.ΓSpecIso C).hom.hom,
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1.eq_iff]

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
