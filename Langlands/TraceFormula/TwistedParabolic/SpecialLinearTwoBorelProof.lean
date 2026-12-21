import Langlands.TraceFormula.TwistedParabolic.SpecialLinearTwoBorelStatement
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Reductive.SpecialLinearRoots
import Langlands.GroupScheme.Derived.GeneralLinearDerived
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit

/-! # The upper triangular minimal standard parabolic of split SL₂ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

namespace SpecialLinearTwoBorel

open SpecialLinear.FinSucc

variable {F : Type u} [Field F]

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin 1))

/-- The diagonal entries of the torus matrix of a constant family. -/
theorem torusEntry_const {A : Type*} [CommRing A] (s : Aˣ) (p : Fin 2) :
    torusEntry (fun _ : ULift.{u} (Fin 1) => s) p = s ^ weightCoord 1 p 0 := by
  rw [torusEntry, Fintype.prod_unique]
  rfl

/-- A cocharacter of the diagonal torus of `SL₂`, viewed in `GL₂`, is the diagonal cocharacter
`t ↦ diag(t ^ m, t ^ (-m))` of its coordinate `m`. -/
theorem comp_inclusion_eq (zeta : cocharacterLattice 𝔻) :
    (CommGroupScheme.groupHom zeta ≫ diagonalTorus 1 (CommRingCat.of F)) ≫
        SpecialLinear.inclusion (Fin 2) (CommRingCat.of F) =
      GeneralLinear.diagonalCocharacter (Fin 2) (CommRingCat.of F)
        (fun p => GeneralLinear.cocharacterCoordEquiv (Fin 1) F zeta 0 * weightCoord 1 p 0) := by
  apply hom_ext_points
  intro T x
  apply (GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    SpecialLinear.pointsEquiv_inclusion, pointsEquiv_diagonalTorus,
    GeneralLinear.pointsEquiv_diagonalCocharacter]
  have hz : splitTorus.pointsEquiv (ULift.{u} (Fin 1)) T
      (x ≫ (CommGroupScheme.groupHom zeta).hom.hom) =
        fun _ => Gm.pointsEquiv _ T x ^ GeneralLinear.cocharacterCoordEquiv (Fin 1) F zeta 0 := by
    conv_lhs => rw [← (splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin 1))).symm_apply_apply
      zeta]
    rw [splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
    funext c
    rw [Subsingleton.elim c ⟨0⟩]
    rfl
  rw [hz]
  apply Units.ext
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_torusMatrix,
    GeneralLinear.coe_diagonalUnits]
  congr 1
  funext p
  rw [torusEntry_const, ← zpow_mul]

/-- For a cocharacter with positive coordinate, a point of `SL₂` lies in its dynamic parabolic
exactly when the lower left entry of its matrix vanishes. -/
theorem mem_parabolic_iff (zeta : cocharacterLattice 𝔻)
    (hm : 0 < GeneralLinear.cocharacterCoordEquiv (Fin 1) F zeta 0)
    {S : Over (Spec (CommRingCat.of F))}
    (x : S ⟶ (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)).X) :
    x ∈ (Dynamic.parabolic
        (CommGroupScheme.groupHom zeta ≫ diagonalTorus 1 (CommRingCat.of F))).carrier S ↔
      (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) S x).val 1 0 = 0 := by
  rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ _
      (SpecialLinear.isClosedSubgroup_inclusion (Fin 2) (CommRingCat.of F)),
    SubgroupFunctor.mem_comap, comp_inclusion_eq, GeneralLinear.parabolic_diagonalCocharacter,
    GeneralLinear.mem_blockParabolic, SpecialLinear.pointsEquiv_inclusion]
  constructor
  · intro h
    exact h 1 0 (by simp [weightCoord_apply]; omega)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp [weightCoord_apply] at hij ⊢
    · omega
    · exact h

/-- The pairing of the upper right root with a cocharacter is twice its coordinate. -/
theorem latticePairing_rootChar_zero_one (zeta : cocharacterLattice 𝔻) :
    latticePairing 𝔻 (rootChar 1 F 0 1) zeta =
      2 * GeneralLinear.cocharacterCoordEquiv (Fin 1) F zeta 0 := by
  rw [GeneralLinear.latticePairing_coord, characterCoordEquiv_rootChar, Fin.sum_univ_one]
  simp [weightCoord_apply]

/-- Every root of the diagonal torus of `SL₂` that pairs positively with the cocharacter of
weight one pairs to `2` with it. -/
theorem latticePairing_eq_two_of_mem_positive {β : characterLattice 𝔻}
    (hβ : β ∈ positiveRelativeRoots (diagonalTorus 1 (CommRingCat.of F))
      (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ)))) :
    latticePairing 𝔻 β (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))) = 2 := by
  obtain ⟨hroot, hpos⟩ := hβ
  obtain ⟨p, q, hpq, hc⟩ := exists_coord_of_mem_roots hroot
  rw [GeneralLinear.latticePairing_coord, Fin.sum_univ_one, hc,
    GeneralLinear.cocharacterCoordEquiv_cocharacterOfWeights] at hpos ⊢
  fin_cases p <;> fin_cases q <;> simp [weightCoord_apply] at hpq hpos ⊢

/-- The upper right root is a simple root for the cocharacter of weight one. -/
theorem rootChar_mem_simpleRelativeRoots :
    rootChar 1 F 0 1 ∈ simpleRelativeRoots (diagonalTorus 1 (CommRingCat.of F))
      (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))) := by
  have hpos : rootChar 1 F 0 1 ∈ positiveRelativeRoots (diagonalTorus 1 (CommRingCat.of F))
      (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))) := by
    refine ⟨rootChar_mem_roots (by decide), ?_⟩
    rw [latticePairing_rootChar_zero_one,
      GeneralLinear.cocharacterCoordEquiv_cocharacterOfWeights]
    norm_num
  refine ⟨hpos, ?_⟩
  rintro ⟨β, hβ, β', hβ', hsum⟩
  have h := congrArg (fun χ => latticePairing 𝔻 χ
    (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ)))) hsum
  simp only [map_add, LinearMap.add_apply] at h
  rw [latticePairing_eq_two_of_mem_positive hpos, latticePairing_eq_two_of_mem_positive hβ,
    latticePairing_eq_two_of_mem_positive hβ'] at h
  norm_num at h

end SpecialLinearTwoBorel

open SpecialLinearTwoBorel SpecialLinear.FinSucc in
/-- **The minimal standard parabolic of split `SL₂`.** For the diagonal torus and the cocharacter
of weight one, a point of `SL₂` lies in the minimal standard parabolic exactly when the lower left
entry of its matrix vanishes. -/
theorem specialLinearTwoBorel : SpecialLinearTwoBorelStatement.{u} := by
  intro F _ S x
  rw [mem_standardParabolic]
  constructor
  · intro h
    refine (mem_parabolic_iff _ ?_ x).1 (h _ ⟨Set.empty_subset _, by simp, fun α hα _ => hα.1.2⟩)
    rw [GeneralLinear.cocharacterCoordEquiv_cocharacterOfWeights]
    norm_num
  · intro h zeta hzeta
    have hpos := hzeta.2.2 _ rootChar_mem_simpleRelativeRoots (Set.notMem_empty _)
    rw [latticePairing_rootChar_zero_one] at hpos
    exact (mem_parabolic_iff zeta (by omega) x).2 h

section Endpoints

open GroupScheme.SpecialLinear.FinSucc

variable (F : Type u) [Field F]

local notation "ν₁" => GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))
local notation "ι₁" => diagonalTorus 1 (CommRingCat.of F)

/-- Pairing with weight one reads off the only coordinate of a character. -/
private theorem weightOne_generic : IsGenericCocharacter ι₁ ν₁ := by
  intro α hα h
  rw [GeneralLinear.latticePairing_coord, GeneralLinear.cocharacterCoordEquiv_cocharacterOfWeights,
    Fin.sum_univ_one, mul_one] at h
  apply (mem_relativeRoots.mp hα).1
  apply (GeneralLinear.characterCoordEquiv (Fin 1) F).injective
  rw [map_zero]
  funext i
  rw [Subsingleton.elim i 0]
  exact h

/-- The two diagonal weights in the defining representation are `1` and `-1`. -/
private theorem weightOne_inclusion :
    (CommGroupScheme.groupHom ν₁ ≫ ι₁) ≫ SpecialLinear.inclusion (Fin 2) (CommRingCat.of F) =
      GeneralLinear.diagonalCocharacter (Fin 2) (CommRingCat.of F) (fun i => weightCoord 1 i 0) := by
  apply hom_ext_points
  intro T t
  apply (GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of F) T).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, SpecialLinear.pointsEquiv_inclusion,
    Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_diagonalTorus,
    GeneralLinear.pointsEquiv_diagonalCocharacter]
  have ht : splitTorus.pointsEquiv (ULift.{u} (Fin 1)) T
      (t ≫ (CommGroupScheme.groupHom ν₁).hom.hom) =
      fun _ => Gm.pointsEquiv _ T t ^ (1 : ℤ) :=
    splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm F (ULift.{u} (Fin 1)) (fun _ => 1) t
  rw [ht]
  apply Units.ext
  change (torusMatrix (fun _ : ULift.{u} (Fin 1) => Gm.pointsEquiv _ T t ^ (1 : ℤ))).val = _
  rw [coe_torusMatrix, GeneralLinear.coe_diagonalUnits]
  congr 1
  funext i
  rw [torusEntry, Fintype.prod_unique, zpow_one]
  rfl

/-- For every field and every test scheme, the minimal standard parabolic for the
weight-one cocharacter of split `SL₂` consists of the upper triangular matrices. -/
theorem specialLinearTwoBorel_via_endpoints : SpecialLinearTwoBorelStatement.{u} := by
  intro F _ S x
  have hi := (isMaximalTorus_diagonalTorus 1 F).isMaximalSplitTorus
    (isSplitTorus_diagonalTorus 1 F)
  have hp := (standardParabolicEndpoints F _ (SpecialLinear.isConnectedReductive F (Fin 2) 0)
    _ _ hi _ (weightOne_generic F)).1
  rw [hp, Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ _
    (SpecialLinear.isClosedSubgroup_inclusion (Fin 2) (CommRingCat.of F)),
    weightOne_inclusion, GeneralLinear.parabolic_diagonalCocharacter,
    SubgroupFunctor.mem_comap, GeneralLinear.mem_blockParabolic, SpecialLinear.pointsEquiv_inclusion]
  have hlt : ∀ i j : Fin 2, weightCoord 1 i 0 < weightCoord 1 j 0 ↔ i = 1 ∧ j = 0 := by decide
  refine ⟨fun h => h 1 0 ((hlt 1 0).2 ⟨rfl, rfl⟩), ?_⟩
  intro h i j hij
  obtain ⟨rfl, rfl⟩ := (hlt i j).1 hij
  exact h

end Endpoints

end Langlands.TraceFormula.TwistedParabolic
