import Langlands.Stabilization.StandardModel.AdjointTensors
import Mathlib.RepresentationTheory.Basic

/-! # Standard parameter labels for the classical adjoint decomposition -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open AdjointTensors MultiplicityGroup MultiplicityForms TensorBlocks ArthurStandard
namespace ClassicalLabels

universe v
variable {P : Type v} [Group P] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {m n : ℕ}

/-- The Rankin–Selberg action on a rectangle. -/
def rankin (A : Rep P I) (B : Rep P J) : Representation ℂ P (Matrix I J ℂ) where
  toFun t :=
    { toFun := fun X => mat A t * X * (mat B t)ᵀ
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  map_one' := by ext X k l; simp [mat]
  map_mul' x y := by
    apply LinearMap.ext
    intro X
    simp [mat, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Restriction to the symmetric or alternating square. -/
def signed (A : Rep P I) (η : ℂ) : Representation ℂ P ↥(Signed I η) :=
  (rankin A A).subrepresentation (Signed I η) (by
    intro g X hx
    change mat A g * X * (mat A g)ᵀ ∈ Signed I η
    rw [Signed, Module.End.mem_eigenspace_iff] at hx ⊢
    change Xᵀ = η • X at hx
    change (mat A g * X * (mat A g)ᵀ)ᵀ = η • (mat A g * X * (mat A g)ᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hx,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc])

def rectangle (A : Rep P I) (B : Rep P J) (j : Slots m n) : Label P :=
  ⟨m,n,j,Matrix I J ℂ,rankin A B⟩

def diagonal (A : Rep P I) (η : ℂ) (j : Slots m m) : Label P :=
  ⟨m,m,j,↥(Signed I (η * (-1 : ℂ)^j.val)),signed A _⟩

/-- The compatibility of the signs on the two standard tensor legs. -/
def Compatible {d : Shape} (c : MultiplicityFamily.Cell d) (m n : ℕ) (ε δ : ℂ) : Prop :=
  ∃ τ : ℂ, τ * τ = 1 ∧ c.a.sign * ε * (-1)^m = τ ∧ c.b.sign * δ * (-1)^n = τ

/-- Common perfectness and parity facts also used for tensor induction. -/
def SignRules : Prop :=
  (∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (b : LinearMap.BilinForm ℂ V), b.Nondegenerate → b.IsPerfPair) ∧
  (∀ (m : ℕ) (j : Slots m m), (-1 : ℂ) ^ ArthurTensor.degree m m j = 1) ∧
  ∀ {d : Shape} (c : MultiplicityFamily.Cell d) {m n : ℕ} (j : Slots m n) (ε δ : ℂ),
    Compatible c m n ε δ → c.a.sign * c.b.sign * (ε * δ) * (-1)^ArthurTensor.degree m n j = 1

end ClassicalLabels
open ClassicalLabels

universe v

def ClassicalLabelsStatement : Prop := TensorDualityStatement.{0,0} → SignRules ∧
  ∀ {P : Type v} [Group P] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Rep P I) (B : Rep P J) (X : (Matrix I I ℂ)ˣ) (Y : (Matrix J J ℂ)ˣ),
  (∀ (C : Rep P I) (D : Rep P J), Dual A C X → Dual B D Y →
    ∀ {m n : ℕ} (j : Slots m n), Paired (rectangle A B j) (rectangle C D j)) ∧
  (∀ C : Rep P I, Dual A C X → ∀ η : ℂ, η * η = 1 →
    ∀ {m : ℕ} (j : Slots m m), Paired (diagonal A η j) (diagonal C η j)) ∧
  ∀ {d : Shape} (c : MultiplicityFamily.Cell d),
    (Dual A A X → Dual B B Y → ∀ ε δ : ℂ, X.valᵀ = ε • X.val → Y.valᵀ = δ • Y.val →
      ∀ {m n : ℕ} (j : Slots m n), Compatible c m n ε δ → Polarized c (rectangle A B j)) ∧
    (c.a.sign * c.b.sign = 1 → Dual A A X → ∀ ε : ℂ, ε * ε = 1 → X.valᵀ = ε • X.val →
      ∀ η : ℂ, η * η = 1 → ∀ {m : ℕ} (j : Slots m m), Polarized c (diagonal A η j)) ∧
    (c.a.sign * c.b.sign = 1 → ∀ C : Rep P I, Dual A C X →
      ∀ {m : ℕ} (j : Slots m m), Polarized c (rectangle A C j))

end Langlands.Stabilization.StandardModel
