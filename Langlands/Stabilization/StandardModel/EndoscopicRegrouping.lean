import Langlands.Stabilization.StandardModel.FibreComparison

/-! # Regrouping the endoscopic terms by elliptic class -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Coefficient FibreComparison

universe u v w

namespace EndoscopicRegrouping

/-- Finite groups for one orbit of pairs. In the full centralizer component
    group `C`, the subgroups `A` and `T` come from the endoscopic dual group
    and from the centralizer in the ambient identity component, respectively. -/
structure Orbit (I : Type) [Group I] where
  Out : Type w
  [outGroup : Group Out]
  [outFinite : Fintype Out]
  outer : Subgroup Out
  C : Type
  [cGroup : Group C]
  [cFinite : Finite C]
  A : Subgroup C
  T : Subgroup C
  Z : Type
  [zGroup : Group Z]
  [zFinite : Finite Z]
  centre : Z →* A
  stab : Subgroup I
  outer_order : Nat.card outer = A.index
  stab_order : Nat.card stab = T.index
  dim : ℕ
  H : Subgroup (ComplexGL dim)
  components : componentOrder H = centre.range.index

attribute [instance] Orbit.outGroup Orbit.outFinite Orbit.cGroup Orbit.cFinite
  Orbit.zGroup Orbit.zFinite

variable {I : Type} [Group I] {Y : Type v} {n : ℕ}
    (G : Subgroup (ComplexGL n)) (R : I → Finset (ComplexGL n))
    (B : Y → Orbit.{w} I)

/-- The quotient used to evaluate the connected constant on the endoscopic side. -/
def QuotientAt (o : Orbit.{w} I) (K : Subgroup (ComplexGL n)) : Prop :=
  componentOrder K = Nat.card o.T ∧
  Reductive (neutral K) ∧ neutral (neutral K) = neutral K ∧
  Reductive (neutral o.H) ∧ neutral (neutral o.H) = neutral o.H ∧
  ∃ q : neutral K →* neutral o.H, CentralQuotient q ∧
    Nat.card q.ker = Nat.card o.centre.ker

/-- Splitting the full orbits into connected ones, with representatives
    indexed by their component after translation. -/
abbrev Classes := (Σ y, I ⧸ (B y).stab) ≃ Σ x, ↥(R x)

/-- The geometric and sign identifications for a single test. The component
    `original y c` is read before translating by the distinguished involution. -/
structure Matches (e : Classes R B) (z : ComplexGL n) (m : I)
    (original : ∀ y, I ⧸ (B y).stab → I) (ε a : Y → ℂ)
    (sign : I → ℂ) (b : I → ComplexGL n → ℂ) : Prop where
  central : ∀ g ∈ neutral G, g * z = z * g
  involution : m * m = 1
  quotient : ∀ y c, QuotientAt (B y) (cent G (z * (e ⟨y,c⟩).2.val))
  component : ∀ y c, original y c = m * (e ⟨y,c⟩).1
  signs : ∀ y c, ε y = sign (m * original y c)
  values : ∀ y c, a y = b (original y c) (z * (e ⟨y,c⟩).2.val)

/-- Sum over the ambient lifts and the outer orbits of datum and parameter
    pairs, after transport of the summands. -/
def lifted [Fintype Y] (L : Type u) [Fintype L] (σ : Sigma) (κ : ℕ) (ε a : Y → ℂ) : ℂ :=
  ∑ _ : L, ∑ y, ∑ _ : (B y).Out ⧸ (B y).outer,
    (κ : ℂ)⁻¹ * (Nat.card (B y).Z : ℂ)⁻¹ * (Nat.card (B y).Out : ℂ)⁻¹ *
      (componentOrder (B y).H : ℂ)⁻¹ * σ (neutral (B y).H) * ε y * a y

end EndoscopicRegrouping

open EndoscopicRegrouping

/-- Cancellation of the finite indices and the central quotient factor,
    followed by translation and summation over the component fibres. -/
def EndoscopicRegroupingStatement : Prop :=
  ∀ (σ : Sigma), SigmaQuotient σ →
    ∀ {I : Type} [Group I] [Fintype I] {Y : Type v} [Fintype Y] {n : ℕ}
      (G : Subgroup (ComplexGL n)) (R : I → Finset (ComplexGL n))
      (B : Y → Orbit.{w} I) (e : Classes R B) (z : ComplexGL n) (m : I)
      (original : ∀ y, I ⧸ (B y).stab → I) (ε a : Y → ℂ) (sign : I → ℂ)
      (b : I → ComplexGL n → ℂ) (L : Type u) [Fintype L] (κ : ℕ),
      Matches G R B e z m original ε a sign b →
      (∀ y, Nat.card (B y).Out * Nat.card (B y).Z * componentOrder (B y).H =
        (B y).outer.index * Nat.card (B y).stab * Nat.card (B y).T * Nat.card (B y).centre.ker) ∧
      lifted B L σ κ ε a = (Fintype.card L : ℂ) / κ / Fintype.card I *
        ∑ x, sign x * endoscopic σ G (R x) (fun s => b (m * x) (z * s))

end Langlands.Stabilization.StandardModel
