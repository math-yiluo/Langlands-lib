import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Cylindrical decomposition over sign-invariant sets and adjacency of its sections

Points of `ℝ^(n+1)` are written `Fin.cons t x` with `t : ℝ` the first coordinate (the fibre
coordinate, the variable `X 0`) and `x : Fin n → ℝ` the remaining ones (the base). A finite
family `Q` of polynomials in `X 0, …, X n` that is quasi-monic in `X 0` and closed under
`∂/∂X 0` has a finite family `P'` of polynomials in the base variables with the following
property: over every preconnected `P'`-sign-invariant set `C` of the base, the real roots in
the fibre coordinate of the members of `Q` are the values of finitely many continuous
functions, strictly ordered over `C`, each member of `Q` has constant sign on every graph
and every band they cut out over `C`, and these functions extend continuously to the
closure of `C`, where their values are still exactly the roots of the members of `Q`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

open MvPolynomial

/-- Let `Q` be a finite family of real polynomials in `X 0, …, X n` such that

* every member of `Q` is quasi-monic in `X 0`: under `finSuccEquiv` it is a polynomial in
  `X 0` over the polynomials in the remaining variables whose leading coefficient is a
  nonzero constant;
* `Q` is closed under the partial derivative `∂/∂X 0`, apart from the zero polynomial.

Then there is a finite family `P'` of real polynomials in the `n` base variables such that
for every preconnected set `C ⊆ ℝ^n` on which each member of `P'` has constant sign there
are `l` real functions `ξ 0, …, ξ (l - 1)` on `ℝ^n` with

* every `ξ j` continuous on the closure of `C`;
* `ξ 0 x < ξ 1 x < ⋯ < ξ (l - 1) x` for `x ∈ C`;
* for `x` in the closure of `C`, the real numbers `t` such that some member of `Q`
  vanishes at `Fin.cons t x` are exactly the values `ξ j x`;
* every member of `Q` has the same sign at `Fin.cons s x` and `Fin.cons t y` whenever
  `x, y ∈ C` and `s - ξ j x` and `t - ξ j y` have the same sign for every `j`, that is,
  every member of `Q` has constant sign on each graph of a `ξ j` over `C` and on each band
  between consecutive graphs (including the two unbounded bands). -/
def CylindricalAdjacencyStatement : Prop :=
  ∀ (n : ℕ) (Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)),
    (∀ q ∈ Q, ∃ c : ℝ, c ≠ 0 ∧ (finSuccEquiv ℝ n q).leadingCoeff = C c) →
    (∀ q ∈ Q, pderiv 0 q ≠ 0 → pderiv 0 q ∈ Q) →
    ∃ P' : Finset (MvPolynomial (Fin n) ℝ),
      ∀ Z : Set (Fin n → ℝ), IsPreconnected Z →
        (∀ p ∈ P', ∀ x ∈ Z, ∀ y ∈ Z, SignType.sign (eval x p) = SignType.sign (eval y p)) →
        ∃ (l : ℕ) (ξ : Fin l → (Fin n → ℝ) → ℝ),
          (∀ j, ContinuousOn (ξ j) (closure Z)) ∧
          (∀ x ∈ Z, StrictMono fun j => ξ j x) ∧
          (∀ x ∈ closure Z, ∀ t : ℝ,
            (∃ q ∈ Q, eval (Fin.cons t x : Fin (n + 1) → ℝ) q = 0) ↔ ∃ j, ξ j x = t) ∧
          (∀ q ∈ Q, ∀ x ∈ Z, ∀ y ∈ Z, ∀ s t : ℝ,
            (∀ j, SignType.sign (s - ξ j x) = SignType.sign (t - ξ j y)) →
            SignType.sign (eval (Fin.cons s x : Fin (n + 1) → ℝ) q) =
              SignType.sign (eval (Fin.cons t y : Fin (n + 1) → ℝ) q))

end Langlands.Topology.SemialgebraicTriangulation
