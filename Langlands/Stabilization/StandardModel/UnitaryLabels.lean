import Langlands.Stabilization.StandardModel.ClassicalLabels
import Langlands.Stabilization.StandardModel.UnitaryDuality

/-! # Standard parameter labels for the unitary adjoint decomposition -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel
open Endoscopy.ClassicalReflection AdjointTensors ArthurStandard UnitaryPairs UnitaryDuality

universe v
namespace UnitaryLabels
variable {Γ : Type v} [Group Γ] {H : Subgroup Γ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {m n : ℕ}
  (hp : UnitaryPairsStatement.{v}) (hi : H.index = 2) (t : Γ) (ht : t ∉ H)
  (a : Block H I) (b : Block H J) (δ : ℂ) (hδ : δ * δ = 1)

/-- Transfer the representation laws along the induced model, keeping both
matrix coordinates on the original space. -/
def opposite : Representation ℂ Γ (Pair I J) where
  toFun x :=
    { toFun := act a b δ x
      map_add' := by
        obtain ⟨ρ, _, e, _, he⟩ := (hp hi t ht I J a b).1 δ hδ
        intro X Y
        apply e.injective
        rw [he, map_add, map_add, map_add, he, he]
      map_smul' := by
        obtain ⟨ρ, _, e, _, he⟩ := (hp hi t ht I J a b).1 δ hδ
        intro r X
        apply e.injective
        rw [RingHom.id_apply, he, map_smul, map_smul, map_smul, he] }
  map_one' := by
    obtain ⟨ρ, _, e, _, he⟩ := (hp hi t ht I J a b).1 δ hδ
    apply LinearMap.ext
    intro X
    exact e.injective ((he 1 X).trans (by rw [map_one]; rfl))
  map_mul' x y := by
    obtain ⟨ρ, _, e, _, he⟩ := (hp hi t ht I J a b).1 δ hδ
    apply LinearMap.ext
    intro X
    change act a b δ (x*y) X = act a b δ x (act a b δ y X)
    apply e.injective
    rw [he, map_mul, he, he]
    rfl

/-- The equal-coordinate subspace carries one signed Asai action. -/
def equal : Representation ℂ Γ (Sq I) :=
  let ρ := opposite hp hi t ht a a δ hδ
  { toFun := fun x => (LinearMap.fst ℂ (Sq I) (Sq I)).comp
      ((ρ x).comp (LinearMap.id.prod LinearMap.id))
    map_one' := by
      apply LinearMap.ext
      intro X
      change (ρ 1 (X,X)).1 = X
      rw [map_one]
      rfl
    map_mul' := by
      intro x y
      apply LinearMap.ext
      intro X
      change (ρ (x*y) (X,X)).1 = (ρ x ((ρ y (X,X)).1,(ρ y (X,X)).1)).1
      rw [map_mul]
      rfl }

def rectangle (j : Slots m n) : Label Γ :=
  ⟨m,n,j,Pair I J,opposite hp hi t ht a b δ hδ⟩

theorem slotSign (δ : ℂ) (hδ : δ * δ = 1) (j : ℕ) : (δ * (-1)^j) * (δ * (-1)^j) = 1 := by
  rw [mul_mul_mul_comm, hδ, ← sq, ← pow_mul, mul_comm j, pow_mul]
  norm_num

/-- Here `δ` includes the transpose sign on the multiplicity space. -/
def diagonal (j : Slots m m) : Label Γ :=
  ⟨m,m,j,Sq I,equal hp hi t ht a (δ * (-1)^j.val) (slotSign δ hδ j.val)⟩

end UnitaryLabels
open UnitaryLabels

/-- Construct the pairings directly from the conjugate-dual matrices, with
the full coset square present in the two parity hypotheses. -/
def UnitaryLabelsStatement : Prop := ClassicalLabels.SignRules → UnitaryDualityStatement.{v} →
  ∀ (hp : UnitaryPairsStatement.{v}) {Γ : Type v} [Group Γ] {H : Subgroup Γ}
    (hi : H.index = 2) (t : Γ) (ht : t ∉ H) {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a : Block H I) (b : Block H J)
    (A : (Sq I)ˣ) (B : (Sq J)ˣ) (δ : ℂ) (hδ : δ * δ = 1),
    (∀ (a' : Block H I) (b' : Block H J), Conjugate a a' t A → Conjugate b b' t B →
      ∀ {m n : ℕ} (j : Slots m n), Paired (rectangle hp hi t ht a b δ hδ j)
        (rectangle hp hi t ht a' b' δ hδ j)) ∧
    (∀ a' : Block H I, Conjugate a a' t A → ∀ {m : ℕ} (j : Slots m m),
      Paired (diagonal hp hi t ht a δ hδ j) (diagonal hp hi t ht a' δ hδ j)) ∧
    ∀ {d : MultiplicityGroup.Shape} (c : MultiplicityFamily.Cell d),
      (Conjugate a a t A → Conjugate b b t B → ∀ ε ζ : ℂ, ε * ε = 1 → ζ * ζ = 1 →
        A.valᵀ = ε • (A.val * (a.g (t*t)).val) → B.valᵀ = ζ • (B.val * (b.g (t*t)).val) →
        ∀ {m n : ℕ} (j : Slots m n), ClassicalLabels.Compatible c m n ε ζ →
          Polarized c (rectangle hp hi t ht a b δ hδ j)) ∧
      (c.a.sign * c.b.sign = 1 → Conjugate a a t A → ∀ ε : ℂ, ε * ε = 1 →
        A.valᵀ = ε • (A.val * (a.g (t*t)).val) → ∀ {m : ℕ} (j : Slots m m),
          Polarized c (diagonal hp hi t ht a δ hδ j)) ∧
      (c.a.sign * c.b.sign = 1 → ∀ a' : Block H I, Conjugate a a' t A →
        ∀ {m : ℕ} (j : Slots m m), Polarized c (rectangle hp hi t ht a a' δ hδ j))

end Langlands.Stabilization.StandardModel
