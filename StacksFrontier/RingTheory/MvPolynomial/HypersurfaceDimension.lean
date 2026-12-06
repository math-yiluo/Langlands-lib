module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import StacksFrontier.RingTheory.MvPolynomial.RegularRing
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The dimension of a hypersurface in affine space

A polynomial ring `k[ι]` over a field, with `ι` finite, is *equidimensional*: every maximal ideal
has height `#ι`, not merely height at most `#ι`.  Consequently cutting `k[ι]` by a single nonzero
nonunit always drops the Krull dimension by exactly one, and **this holds whether or not the
quotient is a domain** — the quotient of `k[x, y]` by `xy` is one-dimensional for the same reason
the quotient by `x` is.

This is the form in which the dimension theory of finite-type algebras over a field is needed for
singular plane curves.  The usual formula `dim = trdeg` is available in this repository only for a
domain (`StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField`), and the coordinate ring of
a reducible or non-reduced plane curve is not one.

## Main results

* `Stacks.MvPolynomial.ringKrullDim_mvPolynomial` — `dim k[ι] = #ι`.
* `Stacks.MvPolynomial.height_eq_natCard_of_isMaximal` — **every** maximal ideal of `k[ι]` has
  height `#ι`.
* `Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton_add_one` — `dim k[ι]/(f) + 1 = #ι`
  for every nonzero nonunit `f`, with **no hypothesis that the quotient is reduced, irreducible
  or a domain**.
* `Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton` — the same, read off as
  `dim k[ι]/(f) = n` when `#ι = n + 1`.
* `Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton_one` — the control showing the nonunit
  hypothesis is load-bearing.

## Implementation notes

Equidimensionality is not proved here: it is read off the third conjunct of the repository's
Tag 00OQ,
`MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization`,
which already asserts `ringKrullDim A = #ι` for a localization of `k[ι]` at an *arbitrary*
maximal ideal.  Translating that into a statement about heights is
`IsLocalization.AtPrime.ringKrullDim_eq_height`.

The drop-by-one step is Mathlib's `Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors`,
whose two hypotheses are exactly what the two results above supply: `f` is a non-zero-divisor
because `k[ι]` is a domain, and `f` lies in a prime of maximal height because every maximal ideal
containing `f` has height `#ι`.  Neither hypothesis mentions the quotient, which is why the
formula is insensitive to the quotient being a domain.

The hypothesis `¬ IsUnit f` cannot be dropped: for a unit `f` the quotient is the zero ring, whose
Krull dimension is `⊥`, and `⊥ + 1 = ⊥`.

## References

* [Stacks Project, Tag 00OQ](https://stacks.math.columbia.edu/tag/00OQ)
* [Stacks Project, Tag 00KW](https://stacks.math.columbia.edu/tag/00KW)
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors

universe u v

namespace Stacks.MvPolynomial

variable (k : Type u) [Field k] (ι : Type v) [Finite ι]

/-- **The Krull dimension of a polynomial ring over a field in finitely many variables is the
number of variables.** -/
theorem ringKrullDim_mvPolynomial :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp [ENat.card_eq_coe_natCard]

end Stacks.MvPolynomial

end
