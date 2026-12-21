import Langlands.Stabilization.StandardModel.Barred
import Langlands.Stabilization.StandardModel.WeylWeights

/-! # Arthur's constants for complex reductive groups -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

variable {n d : ℕ}

/-- Algebraic coordinates on a complex torus. -/
structure TorusChart (T : Subgroup (ComplexGL n)) where
  closed : Algebraic T
  rank : ℕ
  coord : (Fin rank → ℂˣ) ≃* T
  regular : ∀ i j, ∃ p : MvPolynomial (Bool × Fin rank) ℂ, ∀ z : Fin rank → ℂˣ,
    MvPolynomial.eval (fun u =>
      ((if u.1 then z u.2 else (z u.2)⁻¹) : ℂˣ).val) p = (coord z).val.val i j
  inverse_regular : ∀ i, MatrixRegular T (fun x => (coord.symm x i).val)

/-- Character in the coordinates of a torus. -/
def torusCharacter (α : Fin d → ℤ) (z : Fin d → ℂˣ) : ℂ :=
  ∏ i, ((z i ^ α i : ℂˣ) : ℂ)

/-- Tangency at the identity, tested on the ideal of all equations of `H`. -/
def Tangent (H : Subgroup (ComplexGL n)) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ p : MvPolynomial (Fin n × Fin n) ℂ,
    (∀ y ∈ H, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) →
    (MvPolynomial.aeval (fun ij : Fin n × Fin n =>
      Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) +
        Polynomial.X * Polynomial.C (X ij.1 ij.2)) p).coeff 1 = 0

/-- The nonzero weights for the adjoint action of the torus. -/
def IsRoot (H : Subgroup (ComplexGL n)) {T : Subgroup (ComplexGL n)}
    (c : TorusChart T) (α : Fin c.rank → ℤ) : Prop :=
  α ≠ 0 ∧ ∃ X : Matrix (Fin n) (Fin n) ℂ, X ≠ 0 ∧ Tangent H X ∧
    ∀ z, (c.coord z).val.val * X = torusCharacter α z • (X * (c.coord z).val.val)

/-- A maximal torus in the identity component, with a choice of positive roots. -/
structure BasedTorus (G : Subgroup (ComplexGL n)) where
  T : Subgroup (ComplexGL n)
  chart : TorusChart T
  le : T ≤ neutral G
  maximal : ∀ U, T ≤ U → U ≤ neutral G → Nonempty (TorusChart U) → U = T
  positive : Finset (Fin chart.rank → ℤ)
  chamber : ∃ v : Fin chart.rank → ℝ,
    (∀ α, IsRoot (neutral G) chart α → (∑ i, (α i : ℝ) * v i) ≠ 0) ∧
    (∀ α, α ∈ positive ↔ IsRoot (neutral G) chart α ∧ 0 < ∑ i, (α i : ℝ) * v i)

/-- The full normalizer quotient over `S` with the induced action on characters.
Representatives inducing the same matrix still count separately if their cosets differ. -/
structure WeylFibre (G : Subgroup (ComplexGL n)) (S : Set (ComplexGL n)) where
  base : BasedTorus G
  W : Type
  [finite : Fintype W]
  rep : W → ComplexGL n
  mem : ∀ w, rep w ∈ S ∧ rep w ∈ Subgroup.normalizer (base.T : Set _)
  complete : ∀ x ∈ S, x ∈ Subgroup.normalizer (base.T : Set _) →
    ∃! w, (rep w)⁻¹ * x ∈ base.T
  action : W → Matrix (Fin base.chart.rank) (Fin base.chart.rank) ℤ
  induced : ∀ w α z z', rep w * (base.chart.coord z').val = (base.chart.coord z).val * rep w →
    torusCharacter ((action w).mulVec α) z = torusCharacter α z'

variable {G : Subgroup (ComplexGL n)} {S : Set (ComplexGL n)}

/-- Weyl average for a single component. -/
def iWeight (D : WeylFibre G S) : ℝ :=
  letI := D.finite
  (weylWeight D.base.positive D.action : ℝ)

/-- Cardinality of the full Weyl set. -/
def weylSize (D : WeylFibre G S) : ℕ :=
  letI := D.finite
  Fintype.card D.W

/-- Weight of a union of components with the identity-component denominator. -/
def unionWeight (D : WeylFibre G S) (D₀ : WeylFibre G (neutral G)) : ℝ :=
  (weylSize D : ℝ) / (weylSize D₀ : ℝ) * iWeight D

/-- Subsets saturated under the identity component. -/
def ComponentUnion (H : Subgroup (ComplexGL n)) (U : Set (ComplexGL n)) : Prop :=
  U ⊆ H ∧ ∀ x ∈ U, Component H x ⊆ U

/-- Existence of all finite systems of representatives used in the formula. -/
def SigmaEnumerations : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H →
    ∀ U, ComponentUnion H U → Nonempty (WeylFibre H U) ∧ ∃ R, EllReps H U R

/-- Every algebraic central subgroup can be divided out in the matrix model. -/
def CentralQuotientRealizations : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H →
    ∀ Z : Subgroup H, Z ≤ Subgroup.center H → Algebraic (Z.map H.subtype) →
      Nonempty (Barred H (Z.map H.subtype))

/-- Arthur's central quotient relation in every matrix realization. -/
def SigmaQuotient (σ : Sigma) : Prop :=
  ∀ {k l : ℕ} (H : Subgroup (ComplexGL k)) (K : Subgroup (ComplexGL l)),
    Reductive H → neutral H = H → Reductive K → neutral K = K →
    ∀ q : H →* K, CentralQuotient q → σ H = σ K * (Nat.card q.ker : ℝ)⁻¹

/-- Comparison on a single connected component. -/
def SigmaComponent (σ : Sigma) : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H →
    ∀ g ∈ H, ∀ (D : WeylFibre H (Component H g)) R, EllReps H (Component H g) R →
      iWeight D = eWeight σ H R

/-- Comparison on a union of components as in Arthur's original Theorem 8.1. -/
def SigmaUnion (σ : Sigma) : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H →
    ∀ U, ComponentUnion H U → ∀ (D : WeylFibre H U) (D₀ : WeylFibre H (neutral H)) R,
      EllReps H U R → unionWeight D D₀ = eWeight σ H R

/-- The defining requirements on the constants, extended by zero. -/
def SigmaLaws (σ : Sigma) : Prop :=
  SigmaSupport σ ∧ SigmaQuotient σ ∧ SigmaComponent σ ∧ SigmaUnion σ

/-- Arthur, Proposition 4.1.1, and Mok, Proposition 5.1.1, with the
union normalization of Arthur, Theorem 8.1, equation (8.1). -/
def SigmaStatement : Prop :=
  SigmaEnumerations ∧ CentralQuotientRealizations ∧ ∃! σ : Sigma, SigmaLaws σ

end Langlands.Stabilization.StandardModel
