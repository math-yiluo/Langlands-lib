module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Topology.Sheaves.Init

import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Elements integral over an ideal
-/

/-!
# Integral over an ideal

Let `φ : R → S` be a ring map and let `I ⊂ R` be an ideal. An element `g ∈ S` is
*integral over `I`* if there exists a monic polynomial
`P = x^d + ∑_{j < d} a_j x^j` with coefficients `a_j ∈ I^{d-j}` such that
`P^φ(g) = 0` in `S`. This file records the definition and its specialization to ordinary
integrality.
-/

@[expose] public section

namespace RingHom

/-- An element `g ∈ S` is *integral over the ideal `I ⊂ R`* with respect to the
ring map `φ : R →+* S` if there exists a monic polynomial `P ∈ R[X]` of degree
`d` such that every coefficient `P.coeff j` lies in `I ^ (d - j)`, and `P`
evaluated at `g` via `φ` is zero in `S`.

Since `P` is monic with `d = P.natDegree`, the leading coefficient `P.coeff d`
equals `1 ∈ I ^ 0 = ⊤`, and the coefficients above the degree vanish, so the
condition `∀ j, P.coeff j ∈ I ^ (d - j)` is exactly the Stacks requirement on
the non-leading coefficients `a_j ∈ I ^ (d - j)` for `j < d`. -/
@[stacks 00H2]
def IsIntegralElemOverIdeal {R S : Type*} [CommRing R] [Ring S]
    (φ : R →+* S) (I : Ideal R) (g : S) : Prop :=
  ∃ P : Polynomial R, P.Monic ∧
    (∀ j : ℕ, P.coeff j ∈ I ^ (P.natDegree - j)) ∧
    Polynomial.eval₂ φ g P = 0

end RingHom

end

/-!
# Characterization of elements integral over an ideal

Let `φ : R →+* S` be a ring map and `I ⊂ R` an ideal, and let `A = reesAlgebra I ⊂ R[t]` be the
Rees algebra `∑ Iⁿ tⁿ`, viewed inside `S[t]` via the coefficientwise extension of `φ`.
[Stacks, Tag 00H3] characterizes the elements of `S` integral over `I`
(`RingHom.IsIntegralElemOverIdeal`): `s` is integral over `I` if and only if `C s · t ∈ S[t]` is
integral over `A`.

## Main results

* `isIntegralElem_of_isIntegralOverIdeal`: if `s` is integral over `I`, then `C s · t` is
  integral over `A`.
* `isIntegralElemOverIdeal_of_isIntegralElem`: if `C s · t` is integral over `A`, then `s` is
  integral over `I`.
* `isIntegralElemOverIdeal_iff_isIntegralElem`: [Stacks, Tag 00H3], the equivalence.
-/

@[expose] public section

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### Forward direction -/

/-! ### Converse direction -/

end

/-!
# Elements integral over an ideal form a submodule

Let `φ : R → S` be a ring map and let `I ⊂ R` be an ideal. [Stacks, Tag 00H4] asserts that the
set of elements of `S` integral over `I` (`RingHom.IsIntegralElemOverIdeal`) is an
`R`-submodule of `S`, and that it is stable under multiplication by the elements of `S` integral
over `R`.

## Main definitions

* `Ideal.integralClosureSubmodule`: for an `R`-algebra `S`, the `R`-submodule of `S` of elements
  integral over `I`.

## Main results

* `zero_isIntegralElemOverIdeal`, `mul_left_isIntegralElemOverIdeal`: `0` is integral over `I`,
  and so is `φ r * g` whenever `g` is.
* `add_isIntegralElemOverIdeal`: the sum of two elements integral over `I` is integral over `I`,
  through the Rees algebra characterization `isIntegralElemOverIdeal_iff_isIntegralElem`.
* `mul_isIntegralElemOverIdeal_of_isIntegralElem`: if `s` is integral over `R` and `g` is
  integral over `I`, then `s * g` is integral over `I`.
* `Ideal.exists_submodule_and_mul_isIntegralElemOverIdeal`: [Stacks, Tag 00H4].
-/

@[expose] public section

open Polynomial

section Closure

variable {R S : Type*} [CommRing R] [CommRing S]

variable (S) [Algebra R S]

variable {S}

end Closure

end

/-!
# Elements of an extended ideal are integral over that ideal

Stacks 00H5 — for an integral algebra `R → S` and an ideal `I ⊂ R`, every element of the
extended ideal `I S` is a root of a monic polynomial over `R` whose `j`-th coefficient lies in
`I ^ (n - j)` — is Mathlib's
`Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map`; Mathlib also carries the tag
on the weaker `Polynomial.exists_monic_aeval_eq_zero_forall_mem_of_mem_map`.
-/

@[expose] public section

-- The former @[stacks 00H5] theorem is the Mathlib theorem.

end
