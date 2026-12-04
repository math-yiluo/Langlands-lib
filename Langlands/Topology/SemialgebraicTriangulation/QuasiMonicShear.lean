import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Basic.Real.Basic

/-! # A linear change of variables making polynomials quasi-monic

For a finite family of nonzero real polynomials in the variables `X 0, …, X n`, a shear
`X (j + 1) ↦ X (j + 1) + a j • X 0` fixing `X 0` makes every member quasi-monic in `X 0`:
viewed as a polynomial in `X 0` with coefficients in the polynomials of the remaining
variables (through `MvPolynomial.finSuccEquiv`), its leading coefficient is a nonzero
constant. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

open MvPolynomial

/-- The polynomials substituted by the shear with parameter `a`: `X 0` is kept and
`X (j + 1)` becomes `X (j + 1) + a j * X 0`. Evaluating `shear a p` at a point `x` gives
`p` evaluated at the point with coordinates `x 0` and `x (j + 1) + a j * x 0`. -/
def shearVariables {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
  Fin.cons (X 0) fun j => X j.succ + C (a j) * X 0

/-- The substitution homomorphism of the shear with parameter `a`. -/
def shear {n : ℕ} (a : Fin n → ℝ) : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  aeval (shearVariables a)

/-- For every finite family `P` of nonzero real polynomials in `n + 1` variables there are
real numbers `a 0, …, a (n - 1)` such that, after the shear with parameter `a`, every
member of `P` has a nonzero constant leading coefficient as a polynomial in `X 0` over the
polynomials in the remaining variables. -/
def QuasiMonicShearStatement : Prop :=
  ∀ (n : ℕ) (P : Finset (MvPolynomial (Fin (n + 1)) ℝ)), (∀ p ∈ P, p ≠ 0) →
    ∃ a : Fin n → ℝ, ∀ p ∈ P, ∃ c : ℝ, c ≠ 0 ∧
      (finSuccEquiv ℝ n (shear a p)).leadingCoeff = C c

end Langlands.Topology.SemialgebraicTriangulation
