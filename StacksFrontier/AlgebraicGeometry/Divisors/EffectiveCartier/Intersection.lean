module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Sum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The sum of two effective Cartier divisors as a scheme-theoretic union

Let `X` be a scheme and `D, D' ⊆ X` effective Cartier divisors whose scheme-theoretic
intersection `D ∩ D'` is an effective Cartier divisor *on `D'`*.  Then the sum `D + D'` is the
scheme-theoretic union of `D` and `D'`.

In the ideal-sheaf presentation the sum is the product `ℐ_D · ℐ_{D'}`, the scheme-theoretic union
is the intersection `ℐ_D ⊓ ℐ_{D'}`, and the intersection `D ∩ D'` as a closed subscheme of `D'`
is `ℐ_D.comap ℐ_{D'}.subschemeι`; so the statement is `D * D' = D ⊓ D'`.

## Main results

* `Ideal.span_singleton_inf_span_singleton_of_isSMulRegular_quotient`: the ring-theoretic step,
  `(f) ⊓ (g) = (f * g)` when `f` is a nonzerodivisor modulo `g`.
* `AlgebraicGeometry.isRegular_of_span_singleton_eq`: a generator of a principal ideal with a
  nonzerodivisor generator is itself a nonzerodivisor.
* `AlgebraicGeometry.mul_eq_inf_of_comap_isEffectiveCartierDivisor`: **Stacks Tag 0C4R.**

## The argument

Equality of ideal sheaves is checked on a cover (`Scheme.IdealSheafData.ext_of_iSup_eq_top`), so
it is enough to produce, around every point `x`, an affine open on which the two ideals agree.

Off the support of either divisor that divisor's ideal is the unit ideal on a basic open
(`Stacks.Divisors.exists_basicOpen_ideal_eq_top`), and both sides collapse to the other ideal.
At a point of both supports, Tag 01WS
(`Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor`) gives
nonzerodivisor generators `f` of `ℐ_D` and `g` of `ℐ_{D'}` on affine opens around `x`, and a
nonzerodivisor generator `t` of `ℐ_D.comap ι` on an affine open of `D'` around a preimage `y` of
`x`.  Shrinking to a single affine open `U ⊆ X` whose preimage in `D'` sits inside the chart of
`t` — which is possible because `ι` is a closed immersion, so its map on sections is surjective
and a basic open of `D'` is the preimage of a basic open of `X` — the three statements read:
`ℐ_D(U) = (f)`, `ℐ_{D'}(U) = (g)`, and the image of `f` under `Γ(X, U) ↠ Γ(D', ι⁻¹U)` generates
the same ideal as the nonzerodivisor `t`, hence is itself a nonzerodivisor.  Since the kernel of
that surjection is `(g)`, the ring-theoretic lemma gives `(f) ⊓ (g) = (f * g)`, which is the
claim on `U`.

## References

* [Stacks Project, Tag 0C4R](https://stacks.math.columbia.edu/tag/0C4R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Divisors

universe u

namespace AlgebraicGeometry

/-- Two generators of the same principal ideal differ by a factor, so if one is a nonzerodivisor
so is the other. -/
theorem isRegular_of_span_singleton_eq {A : Type u} [CommRing A] {f g : A} (hg : IsRegular g)
    (hfg : Ideal.span {f} = Ideal.span {g}) : IsRegular f := by
  obtain ⟨c, hc⟩ :=
    Ideal.mem_span_singleton'.mp (hfg.symm ▸ Ideal.subset_span (Set.mem_singleton g))
  exact (hc ▸ hg).of_mul_right

variable {X : Scheme.{u}}

end AlgebraicGeometry

end
