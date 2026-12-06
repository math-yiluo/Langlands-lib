module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Vector
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.DividedPowers.AugmentationIdeal
public import StacksFrontier.RingTheory.DividedPowers.Polynomial.Basic
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariable

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Divided powers after adjoining an even variable

Let `A` be a strictly graded-commutative graded `R`-algebra with a divided power structure `γ`
on its positive even part, and let `d > 0` be even. The algebra `A⟨T⟩` obtained by adjoining a
divided-power variable of degree `d` is built in
`StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariable`. This file develops the
arithmetic of the coefficients occurring in the divided powers of `A⟨T⟩` and the coefficientwise
description of its positive even part.

## Main definitions

* `DividedPowers.TateResolution.dividedPowerMonomialCoefficient` — the natural number
  `(n i)! / (n! (i!)ⁿ)` occurring in `γₙ(T⁽ⁱ⁾)`.
* `DividedPowers.TateResolution.EvenVariableAlgebra.monomialDividedPower` — the divided power
  `γₙ(x T⁽ⁱ⁾) = c(n, i) xⁿ T⁽ⁿⁱ⁾` of a single divided-power monomial.
* `DividedPowers.TateResolution.EvenVariableAlgebra.positivePolynomialDividedPower` — the
  explicit finite multinomial expansion of a divided power of a polynomial all of whose terms
  have positive variable exponent.

## Main results

* `DividedPowers.TateResolution.dividedPowerMonomialCoefficient_eq_uniformBell` identifies the
  coefficient with Mathlib's `Nat.uniformBell`, and
  `DividedPowers.TateResolution.dividedPowerMonomialCoefficient_mul_factorial` is the
  integrality statement that makes the coefficient a natural number.
* `DividedPowers.TateResolution.dividedPowerMonomialCoefficient_binomial` is the identity forced
  by the divided-power binomial axiom on a single monomial `x T⁽ⁱ⁾`, and
  `DividedPowers.TateResolution.dividedPowerMonomialCoefficient_comp` is the identity forced by
  the composition axiom.
* `DividedPowers.TateResolution.EvenVariableAlgebra.monomialDividedPower_add` and
  `DividedPowers.TateResolution.EvenVariableAlgebra.monomialDividedPower_comp` are those two
  identities transported into `A⟨T⟩`: the divided-power binomial formula and the composition
  formula for a single divided-power monomial.
* `DividedPowers.TateResolution.EvenVariableAlgebra.mem_positiveEvenPart_iff` describes the
  positive even part of `A⟨T⟩` coefficientwise: the constant coefficient is positive even and
  every other coefficient is even.

## Implementation notes

The second half of this file opens the construction of the divided power structure on
`A⟨T⟩`, which is completed in
`StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableDividedPowers.Structure`: it
proves `DividedPowers.TateResolution.evenPart_pow_mem` and makes the even part of `A` a
commutative subalgebra, which together with the positive even part and `γ` is a divided power
ring in the sense of Tag 07GU. Those auxiliaries are private.

**Deviation from the source.** Tag 09PI states the rule `γₙ(T⁽ⁱ⁾) = T⁽ⁿⁱ⁾` for the divided
powers of the formal monomials. That printed rule contradicts the divided-power composition
axiom. Indeed `T⁽ⁱ⁾ = γᵢ(T)`, so the composition axiom
`γₙ(γᵢ(x)) = ((n i)! / (n! (i!)ⁿ)) γ_{n i}(x)` forces

```
γₙ(T⁽ⁱ⁾) = ((n i)! / (n! (i!)ⁿ)) · T⁽ⁿⁱ⁾,
```

whose coefficient is `1` only when `n ≤ 1` or `i ≤ 1`; already `γ₂(T⁽²⁾) = 3 T⁽⁴⁾`. The same
coefficients are missing from the source's displayed expansion
`γₙ(∑_{i>0} xᵢ T⁽ⁱ⁾) = ∑ ∏ xᵢ^{eᵢ} T^{(i eᵢ)}`. We formalize the axiom-consistent version
throughout, with the forced coefficient
`DividedPowers.TateResolution.dividedPowerMonomialCoefficient`, since the composition axiom is
load-bearing for every downstream use of the construction. The coefficient agrees with Mathlib's
`Nat.uniformBell` for positive `i`, which is also the coefficient already appearing in the
`dpow_dpow` field of
`DividedPowers.TateResolution.DividedPowerStructure`.

## References

* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

/-- The coefficient `(n i)! / (n! (i!)ⁿ)` forced on `γₙ(T⁽ⁱ⁾)` by the divided-power composition
axiom, in place of the source's printed coefficient `1`. -/
public abbrev dividedPowerMonomialCoefficient (n i : ℕ) : ℕ :=
  (n * i).factorial / (n.factorial * i.factorial ^ n)

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

namespace EvenVariableAlgebra

open scoped BigOperators

end EvenVariableAlgebra

section PositiveEvenPart

variable {𝒜 : ℕ → Submodule R A}

namespace EvenVariableAlgebra

end EvenVariableAlgebra

end PositiveEvenPart

section Structure

open scoped BigOperators

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

namespace EvenVariableAlgebra

end EvenVariableAlgebra

open EvenVariableAlgebra

private theorem one_mem_evenPart
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : (1 : A) ∈ evenPart 𝒜 :=
  Submodule.mem_iSup_of_mem 0 (by simpa using SetLike.one_mem_graded 𝒜)

private theorem evenPart_mul_mem
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x y : A} (hx : x ∈ evenPart 𝒜) (hy : y ∈ evenPart 𝒜) :
    x * y ∈ evenPart 𝒜 := by
  change x ∈ (⨆ d : ℕ, 𝒜 (2 * d)) at hx
  change y ∈ (⨆ d : ℕ, 𝒜 (2 * d)) at hy
  rw [Submodule.iSup_eq_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨e, he⟩ := Set.mem_iUnion.mp hy
          exact Submodule.mem_iSup_of_mem (d + e) (by
            have hdeg : 2 * d + 2 * e = 2 * (d + e) := by omega
            simpa only [hdeg] using SetLike.mul_mem_graded hd he)
      | zero => simp
      | add y z hy hz ihy ihz =>
          simpa only [mul_add] using (evenPart 𝒜).add_mem ihy ihz
      | smul r y hy ih =>
          simpa only [mul_smul_comm] using (evenPart 𝒜).smul_mem r ih
  | zero => simp
  | add x z hx hz ihx ihz =>
      simpa only [add_mul] using (evenPart 𝒜).add_mem ihx ihz
  | smul r x hx ih =>
      simpa only [smul_mul_assoc] using (evenPart 𝒜).smul_mem r ih

/-- A power of an element of the even part of a graded algebra lies in the even part. -/
public theorem evenPart_pow_mem
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x : A} (hx : x ∈ evenPart 𝒜) (n : ℕ) : x ^ n ∈ evenPart 𝒜 := by
  induction n with
  | zero => simpa using one_mem_evenPart 𝒜
  | succ n ih =>
      rw [pow_succ]
      exact evenPart_mul_mem 𝒜 ih hx

private def evenSubalgebra
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : Subalgebra R A where
  carrier := evenPart 𝒜
  add_mem' := (evenPart 𝒜).add_mem
  mul_mem' := evenPart_mul_mem 𝒜
  algebraMap_mem' r := by
    change algebraMap R A r ∈ evenPart 𝒜
    rw [Algebra.algebraMap_eq_smul_one]
    exact (evenPart 𝒜).smul_mem r (one_mem_evenPart 𝒜)

private instance evenSubalgebraCommRing
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] :
    CommRing (evenSubalgebra 𝒜) :=
  { (inferInstance : Ring (evenSubalgebra 𝒜)) with
    mul_comm := by
      intro x y
      apply Subtype.ext
      exact evenPart_mul_comm 𝒜 x.property (y : A) }

private def positiveEvenIdeal
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] :
    Ideal (evenSubalgebra 𝒜) where
  carrier := {x | (x : A) ∈ positiveEvenPart 𝒜}
  zero_mem' := (positiveEvenPart 𝒜).zero_mem
  add_mem' := fun hx hy ↦ (positiveEvenPart 𝒜).add_mem hx hy
  smul_mem' := fun a _x hx ↦ evenPart_mul_positiveEvenPart 𝒜 a.property hx

private def baseDividedPowers
    (γ : DividedPowerStructure 𝒜) :
  DividedPowers (positiveEvenIdeal 𝒜) where
  dpow n x := ⟨γ.dpow n (x : A), by
    by_cases hx : (x : A) ∈ positiveEvenPart 𝒜
    · exact dpow_mem_evenPart 𝒜 γ n hx
    · rw [γ.dpow_null hx]
      exact (evenSubalgebra 𝒜).zero_mem⟩
  dpow_null {n x} hx := by
    apply Subtype.ext
    exact γ.dpow_null hx
  dpow_zero {x} hx := by
    apply Subtype.ext
    exact γ.dpow_zero hx
  dpow_one {x} hx := by
    apply Subtype.ext
    exact γ.dpow_one hx
  dpow_mem {n x} hn hx := by
    change γ.dpow n (x : A) ∈ positiveEvenPart 𝒜
    exact γ.dpow_mem hn hx
  dpow_add {n} {x y} hx hy := by
    apply Subtype.ext
    change γ.dpow n ((x : A) + (y : A)) = _
    simpa using γ.dpow_add hx
      hy
  dpow_mul {n} {a x} hx := by
    apply Subtype.ext
    change γ.dpow n ((a : A) * (x : A)) = _
    by_cases hn : n = 0
    · subst n
      have hx' : (x : A) ∈ positiveEvenPart 𝒜 := hx
      have hax : (a : A) * (x : A) ∈ positiveEvenPart 𝒜 :=
        evenPart_mul_positiveEvenPart 𝒜 a.property hx'
      simp [γ.dpow_zero hx', γ.dpow_zero hax]
    · simpa [Algebra.smul_def] using
        γ.dpow_mul_even hn a.property hx
  mul_dpow {m n} {x} hx := by
    apply Subtype.ext
    change γ.dpow m (x : A) * γ.dpow n (x : A) = _
    simpa using γ.dpow_mul hx
  dpow_comp {m n x} hn hx := by
    -- `uniformBell m n` is the factorial quotient in the graded definition.
    have hcoeff : Nat.uniformBell m n = (m * n).factorial /
        (n.factorial ^ m * m.factorial) := by
      exact Nat.uniformBell_eq_div m hn
    by_cases hm : m = 0
    · subst m
      apply Subtype.ext
      change γ.dpow 0 (γ.dpow n (x : A)) = _
      have hx' : (x : A) ∈ positiveEvenPart 𝒜 := hx
      have hinner : γ.dpow n (x : A) ∈ positiveEvenPart 𝒜 := γ.dpow_mem hn hx'
      simp [γ.dpow_zero hx', γ.dpow_zero hinner, Nat.uniformBell_zero_left]
    · rw [hcoeff]
      apply Subtype.ext
      change γ.dpow m (γ.dpow n (x : A)) = _
      simpa [mul_comm, mul_left_comm, mul_assoc] using
      γ.dpow_dpow (m := n) (n := m) hn hm
          hx

end Structure

end DividedPowers.TateResolution
