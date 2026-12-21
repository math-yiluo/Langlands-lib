import Langlands.TraceFormula.TwistedParabolic.SpecialLinearTwoStatement
import Langlands.TraceFormula.TwistedParabolic.SingleRootProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # Twisted standard parabolics and cutoffs for split SL₂ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme SpecialLinear.FinSucc

section Roots

variable (F : Type u) [Field F]

local notation "T" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin 1))
local notation "i₂" => diagonalTorus 1 (CommRingCat.of F)
local notation "ν" => GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))
local notation "α" => rootChar 1 F 0 1

/-- The upper right entry has weight two on the chosen cocharacter. -/
theorem specialLinearTwo_pairing : latticePairing T α ν = 2 := by
  rw [GeneralLinear.latticePairing_coord, characterCoordEquiv_rootChar,
    GeneralLinear.cocharacterCoordEquiv_cocharacterOfWeights, Fin.sum_univ_one]
  decide

private theorem roots_cases {χ : characterLattice T} (hχ : χ ∈ relativeRoots i₂) :
    χ = α ∨ χ = -α := by
  obtain ⟨p, q, hpq, h⟩ := exists_coord_of_mem_roots hχ
  have hcases : ∀ x y : Fin 2, x ≠ y → x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by decide
  rcases hcases p q hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ((GeneralLinear.characterCoordEquiv (Fin 1) F).injective
      (h.trans (characterCoordEquiv_rootChar 0 1).symm))
  · right
    apply (GeneralLinear.characterCoordEquiv (Fin 1) F).injective
    rw [h, map_neg, characterCoordEquiv_rootChar, neg_sub]

/-- Both relative roots have nonzero pairing with the weight-one cocharacter. -/
theorem specialLinearTwo_generic : IsGenericCocharacter i₂ ν := by
  intro χ hχ
  rcases roots_cases F hχ with rfl | rfl
  · rw [specialLinearTwo_pairing]
    decide
  · rw [map_neg, LinearMap.neg_apply, specialLinearTwo_pairing]
    decide

/-- The upper right root is the only simple relative root. -/
theorem specialLinearTwo_simpleRoots : simpleRelativeRoots i₂ ν = {α} := by
  have hα : α ∈ relativeRoots i₂ := rootChar_mem_roots (by decide)
  have hpos : positiveRelativeRoots i₂ ν = {α} := by
    ext χ
    rw [Set.mem_singleton_iff]
    constructor
    · intro hχ
      rcases roots_cases F hχ.1 with h | h
      · exact h
      · have hlt := hχ.2
        rw [h, map_neg, LinearMap.neg_apply, specialLinearTwo_pairing] at hlt
        omega
    · rintro rfl
      exact ⟨hα, by rw [specialLinearTwo_pairing]; decide⟩
  have hne : α ≠ α + α := fun h => hα.1 (add_left_cancel (h.symm.trans (add_zero α).symm))
  ext χ
  simp only [simpleRelativeRoots, hpos, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨And.left, fun e => ⟨e, by rwa [e]⟩⟩

end Roots

/-- The diagonal torus, generic cocharacter and twisted single-root table for split SL₂. -/
theorem specialLinearTwo : SpecialLinearTwoStatement.{u} := by
  intro F _
  have hi := (isMaximalTorus_diagonalTorus 1 F).isMaximalSplitTorus
    (isSplitTorus_diagonalTorus 1 F)
  refine ⟨hi, specialLinearTwo_generic F, ?_⟩
  exact singleRootTable_of_simpleRelativeRoots_eq_singleton
    (SpecialLinear.isConnectedReductive F (Fin 2) 0) hi
    (specialLinearTwo_generic F) (specialLinearTwo_simpleRoots F)

end Langlands.TraceFormula.TwistedParabolic
