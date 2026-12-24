import Langlands.Stabilization.StandardModel.FibreComparison

/-! # Regrouping the full regular spectral sum by component -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic FibreComparison

universe u v

namespace WeylRegrouping

/-- The choices of ambient lift and the Weyl orbit of a Levi parameter
above each lift. The stabilizer has size equal to the parameter Weyl group. -/
structure Lifts (W : Type) [Fintype W] where
  L : Type u
  [finite : Fintype L]
  Γ : L → Type v
  [group : ∀ l, Group (Γ l)]
  [small : ∀ l, Fintype (Γ l)]
  stab : ∀ l, Subgroup (Γ l)
  order : ∀ l, Nat.card (stab l) = Fintype.card W

attribute [instance] Lifts.finite Lifts.group Lifts.small

variable {W M I : Type} [Fintype W] [Fintype M] [Fintype I]
    {n : ℕ} {G : Subgroup (ComplexGL n)} {S : I → Set (ComplexGL n)}
    (D : ∀ x, WeylFibre G (S x))

/-- The horizontal and vertical descriptions of the normalizer classes.
`M` labels the fibre above a Weyl element. `W₀` labels a connected Weyl group. -/
structure Diagram (W M : Type) where
  W₀ : Type
  [finite : Fintype W₀]
  connected : ∀ x, (D x).W ≃ W₀
  horizontal : (Σ x, (D x).W) ≃ W × M

attribute [instance] Diagram.finite

/-- One regular Weyl term summed over its horizontal fibre. A singular
element contributes zero by the convention for inversion in a field. -/
def row (d : W → ℕ) (r : W → ℂ) (ε a : W → M → ℂ) (w : W) : ℂ :=
  (d w : ℂ)⁻¹ * (Fintype.card M : ℂ)⁻¹ * ∑ j, r w * ε w j * a w j

/-- Spectral terms after transporting each Levi parameter to a representative.
The orbit sum still counts the separate parameters. In rank zero the regular
sum includes the contribution of the ambient connected group. -/
def lifted (Y : Lifts.{u,v} W) (d : W → ℕ) (r : W → ℂ) (ε a : W → M → ℂ) : ℂ :=
  ∑ l : Y.L, (Nat.card (Y.Γ l) : ℂ)⁻¹ *
    ∑ _ : Y.Γ l ⧸ Y.stab l, ∑ w, row d r ε a w

/-- Determinant splitting, the sign identity, and the identification of
values on the regular part. -/
structure Matches (N : Diagram D W M) (κ : ℕ) (d : W → ℕ) (r : W → ℂ)
    (ε a : W → M → ℂ) (sign : I → ℂ) (op : ∀ x, (D x).W → ℂ) : Prop where
  det : ∀ x j, d (N.horizontal ⟨x,j⟩).1 = κ * ((D x).action j - 1).det.natAbs
  signs : ∀ x j, ((D x).action j - 1).det ≠ 0 →
    let p := N.horizontal ⟨x,j⟩
    r p.1 * ε p.1 p.2 = sign x * (rootSign (D x).base.positive ((D x).action j) : ℂ)
  operators : ∀ x j, ((D x).action j - 1).det ≠ 0 →
    let p := N.horizontal ⟨x,j⟩
    a p.1 p.2 = op x j

end WeylRegrouping

open WeylRegrouping

/-- From the lifted sum to the horizontal Weyl average and then to the
component expansion, allowing also a single twisted component. -/
def WeylRegroupingStatement : Prop :=
  ∀ {W M I : Type} [Fintype W] [Nonempty W] [Fintype M] [Nonempty M] [Fintype I]
    {n : ℕ} {G : Subgroup (ComplexGL n)} {S : I → Set (ComplexGL n)}
    (D : ∀ x, WeylFibre G (S x)) (N : Diagram D W M) (Y : Lifts.{u,v} W)
    (κ : ℕ) (d : W → ℕ) (r : W → ℂ) (ε a : W → M → ℂ) (sign : I → ℂ)
    (op : ∀ x, (D x).W → ℂ), Matches D N κ d r ε a sign op →
    Fintype.card W * Fintype.card M = Fintype.card I * Fintype.card N.W₀ ∧
    lifted Y d r ε a = (Fintype.card Y.L : ℂ) / Fintype.card W * ∑ w, row d r ε a w ∧
    lifted Y d r ε a = (Fintype.card Y.L : ℂ) / κ / Fintype.card I *
      ∑ x, sign x * spectral (D x) (op x)

end Langlands.Stabilization.StandardModel
