import Langlands.TraceFormula.HilbertSumTwistPermutation
import Langlands.Automorphic.GroupSchemeWeilCuspidalTransport
import Mathlib.Analysis.Complex.Circle

/-! # Character twists of a multiplicity-one Hilbert sum -/

noncomputable section

universe u v

set_option autoImplicit false

open Langlands.Analysis

namespace Langlands.TraceFormula

/-- A unitary operator which intertwines the action with its character twist permutes a
multiplicity-one Hilbert sum of irreducible invariant summands. -/
def HilbertSumCharacterTwistPermutationStatement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Type v) [Group G] (ρ : G →* (H →L[ℂ] H)),
    (∀ a x, ‖ρ a x‖ = ‖x‖) →
    ∀ (A : Set (Submodule ℂ H)) [∀ P : A, CompleteSpace (P : Submodule ℂ H)],
    (∀ P ∈ A, IsIrreducibleClosedSummand ρ P) →
    IsHilbertSum ℂ (fun P : A => (P : Submodule ℂ H)) (fun P => P.val.subtypeₗᵢ) →
    (∀ P Q, IsIrreducibleClosedSummand ρ P → IsIrreducibleClosedSummand ρ Q →
      ∀ (hPi : ∀ a x, x ∈ P → ρ a x ∈ P) (e : P ≃ₗᵢ[ℂ] Q),
        (∀ a (x : P), (e ⟨ρ a x, hPi a x x.2⟩ : H) = ρ a (e x)) → P = Q) →
    ∀ (ω : G →* Circle) (U : H ≃ₗᵢ[ℂ] H),
      (∀ a x, U (ρ a x) = (ω a : ℂ) • ρ a (U x)) →
      ∃ τ : A ≃ A, ∀ P : A, P.val.map U.toLinearEquiv.toLinearMap = (τ P : Submodule ℂ H)

/-- Regard the character twist as pullback by a shear automorphism of `G × Circle`. -/
theorem hilbertSumCharacterTwistPermutation : HilbertSumCharacterTwistPermutationStatement.{u, v} := by
  intro H _ _ _ G _ ρ hρ A _ hA hSum hOne ω U hU
  let π : G × Circle →* (H →L[ℂ] H) :=
    { toFun := fun g => (g.2 : ℂ) • ρ g.1
      map_one' := by simp
      map_mul' := by
        rintro ⟨g, z⟩ ⟨h, t⟩
        ext1 x
        change ((z * t : Circle) : ℂ) • ρ (g * h) x =
          (z : ℂ) • ρ g ((t : ℂ) • ρ h x)
        rw [map_mul, mul_apply_eq_comp, Circle.coe_mul, map_smul, smul_smul] }
  let θ : G × Circle ≃* G × Circle :=
    { toFun := fun g => (g.1, g.2 * ω g.1)
      invFun := fun g => (g.1, g.2 * (ω g.1)⁻¹)
      left_inv := by rintro ⟨g, z⟩; simp [mul_assoc]
      right_inv := by rintro ⟨g, z⟩; simp [mul_assoc]
      map_mul' := by
        rintro ⟨g, z⟩ ⟨h, t⟩
        change (g * h, z * t * ω (g * h)) = (g * h, (z * ω g) * (t * ω h))
        rw [map_mul, mul_mul_mul_comm z t] }
  have hnorm (g : G × Circle) (x : H) : ‖π g x‖ = ‖x‖ := by
    change ‖(g.2 : ℂ) • ρ g.1 x‖ = ‖x‖
    rw [norm_smul, Circle.norm_coe, hρ, one_mul]
  have hInv (P : Submodule ℂ H) :
      (∀ g x, x ∈ P → π g x ∈ P) ↔ (∀ g x, x ∈ P → ρ g x ∈ P) := by
    constructor
    · intro h g x hx
      have hg := h (g, 1) x hx
      change (↑(1 : Circle) : ℂ) • ρ g x ∈ P at hg
      simpa only [Circle.coe_one, one_smul] using hg
    · intro h g x hx
      exact P.smul_mem (g.2 : ℂ) (h g.1 x hx)
  have hIrr (P : Submodule ℂ H) :
      IsIrreducibleClosedSummand π P ↔ IsIrreducibleClosedSummand ρ P := by
    simp only [IsIrreducibleClosedSummand, hInv]
  refine hilbertSumTwistPermutation H (G × Circle) π hnorm A
    (fun P hP => (hIrr P).mpr (hA P hP)) hSum ?_ θ U ?_
  · intro P Q hP hQ hPi e he
    refine hOne P Q ((hIrr P).mp hP) ((hIrr Q).mp hQ) ((hInv P).mp hPi) e ?_
    intro g x
    have heq : π (g, 1) x = ρ g x := by
      change (↑(1 : Circle) : ℂ) • ρ g x = ρ g x
      rw [Circle.coe_one, one_smul]
    have heq' : π (g, 1) (e x) = ρ g (e x) := by
      change (↑(1 : Circle) : ℂ) • ρ g (e x) = ρ g (e x)
      rw [Circle.coe_one, one_smul]
    exact (congrArg (fun y : P => (e y : H)) (Subtype.ext heq.symm)).trans
      ((he (g, 1) x).trans heq')
  · rintro ⟨g, z⟩ x
    change U ((z : ℂ) • ρ g x) = ((z * ω g : Circle) : ℂ) • ρ g (U x)
    rw [map_smul, hU, Circle.coe_mul, smul_smul]

end Langlands.TraceFormula
