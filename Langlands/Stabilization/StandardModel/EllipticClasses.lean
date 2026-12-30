import Langlands.Stabilization.StandardModel.OrbitCount
import Langlands.Stabilization.StandardModel.SigmaApplication

/-! # Full and connected elliptic classes in a barred parameter centralizer -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient
universe v

namespace EllipticClasses
variable {n : ℕ} {S Z : Subgroup (ComplexGL n)} {B : Barred S Z} {I : Type} [Group I]
    (e : I ≃* B.Components)

/-- A transversal for conjugacy by the whole barred group. -/
def FullReps {Y : Type v} (G : Subgroup (ComplexGL n)) (s : Y → G) : Prop :=
  (∀ y, Elliptic G (s y).val) ∧
  ∀ t : G, Elliptic G t.val → ∃! y, ∃ a : G, a.val * (s y).val * a.val⁻¹ = t.val

/-- Image of the full centralizer of the representative in the component group. -/
def stab (s : B.group) : Subgroup I :=
  (OrbitCount.stabilizer B.group s.val).range.map e.symm.toMonoidHom

/-- The left coset of a conjugating element. -/
def coset (s a : B.group) : I ⧸ stab e s :=
  QuotientGroup.mk (e.symm (OrbitCount.projection B.group a))

end EllipticClasses
open EllipticClasses

/-- Split full conjugacy classes into connected ones with their given representatives. -/
def EllipticClassesStatement : Prop :=
  ∀ {n : ℕ} {S Z : Subgroup (ComplexGL n)} (B : Barred S Z) {I : Type} [Group I]
    (e : I ≃* B.Components) (R : I → Finset (ComplexGL B.m)),
    (∀ x, EllReps B.group (B.component (e x)) (R x)) →
    (∃ (Y : Type) (_ : Fintype Y) (s : Y → B.group), FullReps B.group s) ∧
    (∀ s : B.group, componentOrder (cent B.group s.val) * Nat.card (stab e s) =
      componentOrder (CommutingPair.full B.group s.val)) ∧
    ∀ {Y : Type v} (s : Y → B.group), FullReps B.group s →
      ∃ E : (Σ y, I ⧸ stab e (s y)) ≃ Σ x, ↥(R x),
        ∀ y c, ∃ a : B.group, coset e (s y) a = c ∧
          a.val * (s y).val * a.val⁻¹ = (E ⟨y,c⟩).2.val

end Langlands.Stabilization.StandardModel
