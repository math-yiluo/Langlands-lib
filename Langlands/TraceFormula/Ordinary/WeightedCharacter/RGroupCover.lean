import Langlands.GroupTheory.CentralCocycle
import Langlands.Representation.Classification.ConstituentRelations
import Mathlib.Analysis.Complex.Basic

/-! # Splitting the multiplier of the R-group

Arthur, *On elliptic tempered characters*, §2, pp. 86–87, especially (2.2).
-/

noncomputable section

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

attribute [local instance] trivialCoefficientAction

variable {R : Type u} [Group R] (η : CentralTwoCocycle R ℂˣ)

/-- A central extension with a splitting function for the pullback of `η`. -/
structure Splitting (E : Type u) [Group E] where
  p : E →* R
  surjective : Function.Surjective p
  central : p.ker ≤ Subgroup.center E
  ξ : E → ℂˣ
  one : ξ 1 = 1
  mul (x y : E) : ξ (x * y) = ξ x * ξ y * η (p x, p y)

variable {η} {E : Type u} [Group E]

/-- Arthur's `χ` on the central subgroup `Z`, the kernel of the projection. -/
def Splitting.character (s : Splitting η E) : s.p.ker →* ℂˣ where
  toFun z := s.ξ z.val
  map_one' := s.one
  map_mul' z t := by
    change s.ξ (z.val * t.val) = s.ξ z.val * s.ξ t.val
    rw [s.mul, show s.p z.val = 1 from z.property, η.one_left, mul_one]

/-- Inverting the multiplier and the splitting function uses the same cover. -/
def Splitting.opposite (s : Splitting η E) : Splitting (η.map (invMonoidHom : ℂˣ →* ℂˣ)) E where
  p := s.p
  surjective := s.surjective
  central := s.central
  ξ x := (s.ξ x)⁻¹
  one := by rw [s.one, inv_one]
  mul x y := by
    change (s.ξ (x * y))⁻¹ = (s.ξ x)⁻¹ * (s.ξ y)⁻¹ * (η (s.p x, s.p y))⁻¹
    rw [s.mul, mul_inv, mul_inv]

variable (η) (V : Type v) [AddCommGroup V] [Module ℂ V]

/-- Projective actions with the multiplier on the right of Arthur's equation for `U (g*h)`. -/
def Projective := {U : R → Module.End ℂ V // U 1 = 1 ∧
  ∀ g h : R, U (g * h) = (η (g, h) : ℂ) • (U g * U h)}

variable {η} in
/-- The ordinary actions with the prescribed inverse central character. -/
def Linearized (s : Splitting η E) := {ρ : Representation ℂ E V //
  Classification.HasScalarCharacter ρ s.p.ker.subtype s.character⁻¹}

/-- Existence of a finite cover and the projective-to-linear correspondence on any such cover. -/
def CoverStatement : Prop :=
  ∀ (R : Type u) [Group R] [Fintype R] (η : CentralTwoCocycle R ℂˣ),
    (∃ (E : Type u) (_ : Group E) (_ : Fintype E), Nonempty (Splitting η E)) ∧
    ∀ (E : Type u) [Group E] [Fintype E] (s : Splitting η E),
      ((∀ g h : R, ‖(η (g, h) : ℂ)‖ = 1) → ∀ x : E, ‖(s.ξ x : ℂ)‖ = 1) ∧
      ∀ (V : Type v) [AddCommGroup V] [Module ℂ V],
        ∃ L : Projective η V ≃ Linearized V s,
          (∀ U x, (L U).val x = (s.ξ x : ℂ)⁻¹ • U.val (s.p x)) ∧
          ∀ U (A : Module.End ℂ V), (∀ g, Commute A (U.val g)) ↔
            (∀ x, Commute A ((L U).val x))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
