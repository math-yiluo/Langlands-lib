import Langlands.GroupTheory.CentralCocycle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-! # The scalar subgroup and the multiplier on the R-group

The quotient and product law are from Arthur, *On elliptic tempered characters*,
§2, pp. 85–86. The comparison below allows arbitrary normalized representatives.
-/

noncomputable section

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

attribute [local instance] trivialCoefficientAction

/-- Norm-preserving self-intertwiners indexed by a stabilizer group, with products
specified up to a nonzero scalar. -/
structure WeylAction (W : Type u) [Group W] (V : Type v) [NormedAddCommGroup V]
    [NormedSpace ℂ V] where
  op : W → Module.End ℂ V
  one : op 1 = 1
  norm (w : W) (v : V) : ‖op w v‖ = ‖v‖
  product (g h : W) : ∃ c : ℂˣ, op (g * h) = (c : ℂ) • (op g * op h)

namespace WeylAction

variable {W : Type u} [Group W] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (U : WeylAction W V)

/-- Equality up to a nonzero complex scalar is a group congruence. -/
def scalarCongruence : Con W where
  r g h := ∃ c : ℂˣ, U.op g = (c : ℂ) • U.op h
  iseqv := by
    constructor
    · exact fun g => ⟨1, by simp⟩
    · rintro g h ⟨c, e⟩
      exact ⟨c⁻¹, by rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel]; simp⟩
    · rintro g h k ⟨c, e⟩ ⟨d, f⟩
      exact ⟨c * d, by rw [e, f, smul_smul, Units.val_mul]⟩
  mul' := by
    rintro g g' h h' ⟨c, e⟩ ⟨d, f⟩
    obtain ⟨a, ha⟩ := U.product g h
    obtain ⟨b, hb⟩ := U.product g' h'
    refine ⟨a * c * d * b⁻¹, ?_⟩
    rw [ha, hb, e, f, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

/-- The normal subgroup of elements acting by scalars. -/
abbrev scalarSubgroup : Subgroup W := U.scalarCongruence.subgroup

/-- The R-group attached to the self-intertwiners. -/
abbrev R := W ⧸ U.scalarSubgroup

/-- The canonical projection to the R-group. -/
def project : W →* U.R := QuotientGroup.mk' U.scalarSubgroup

/-- A choice of representatives sending the identity to the identity. -/
structure Representatives where
  rep : U.R → W
  one : rep 1 = 1
  rightInv (r : U.R) : U.project (rep r) = r

variable {U}

/-- The convention of the product formula on p. 86. -/
def HasMultiplier (t : U.Representatives) (η : CentralTwoCocycle U.R ℂˣ) : Prop :=
  ∀ g h, U.op (t.rep (g * h)) = (η (g, h) : ℂ) • (U.op (t.rep g) * U.op (t.rep h))

end WeylAction

open WeylAction

/-- Descent of the projective operators, with the change of multiplier under a new section. -/
def QuotientStatement : Prop :=
  ∀ (W : Type u) [Group W] (V : Type v) [NormedAddCommGroup V] [NormedSpace ℂ V]
      [Nontrivial V] (U : WeylAction W V),
    (∀ w, w ∈ U.scalarSubgroup ↔ ∃ c : ℂˣ, U.op w = (c : ℂ) • 1) ∧
    (∀ x y, U.project x = U.project y ↔ ∃ c : ℂˣ, U.op x = (c : ℂ) • U.op y) ∧
    Nonempty U.Representatives ∧
    ∀ t : U.Representatives,
      Submodule.span ℂ (Set.range (U.op ∘ t.rep)) = Submodule.span ℂ (Set.range U.op) ∧
      ∃ η : CentralTwoCocycle U.R ℂˣ, HasMultiplier t η ∧
        (∀ θ, HasMultiplier t θ → θ = η) ∧ (∀ g h, ‖(η (g, h) : ℂ)‖ = 1) ∧
        ∀ (t' : U.Representatives) (θ : CentralTwoCocycle U.R ℂˣ), HasMultiplier t' θ →
          ∃ b : U.R → ℂˣ, b 1 = 1 ∧ (∀ g, ‖(b g : ℂ)‖ = 1) ∧
            (∀ g, U.op (t'.rep g) = (b g : ℂ) • U.op (t.rep g)) ∧
            ∀ g h, θ (g, h) * (b g * b h) = b (g * h) * η (g, h)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
