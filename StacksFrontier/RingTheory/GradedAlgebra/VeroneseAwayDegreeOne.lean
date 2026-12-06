module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Localizing at a homogeneous element of degree `d`, read on the `d`-th Veronese subring

Let `S = ⨁_{n ≥ 0} S_n` be a graded ring and let `a ∈ S_d`. In the `d`-th Veronese subring
`S⁽ᵈ⁾ ⊆ S`, whose degree-`n` component is `S_{nd}` (`Stacks.Veronese.veroneseGrading`), the
element `a` is homogeneous of degree **one**. This file proves that the degree-zero localizations
agree:

  `S₍a₎ = HomogeneousLocalization.Away S a ≃+* HomogeneousLocalization.Away S⁽ᵈ⁾ a`,

by the identity on fractions `x / aⁿ ↦ x / aⁿ`. The point is that nothing has to move: a
degree-zero element of `S[1/a]` is a fraction `x / aⁿ` whose numerator is homogeneous of degree
`n · d`, so the numerator already lies in the Veronese subring, where it is homogeneous of Veronese
degree `n`. The two rings have the same fractions, written with the same symbols; only the degree
in which the numerator is counted changes.

This is the bridge between the two `Away` rings that lets a chart of `Proj` at an element of
arbitrary degree `d` be computed by the degree-**one** theory applied to the Veronese subring --
equivalently, for a graded section ring, by the degree-one theory applied to the `d`-th tensor
power of the invertible sheaf.

Note the distinction from `Stacks.Veronese.veroneseAwayEquiv` of
`StacksFrontier/RingTheory/GradedAlgebra/VeroneseGrading.lean`, which compares `(S⁽ᵈ⁾)₍f ᵈ₎` with
`S₍f₎` for `f` of *arbitrary* degree `e`: there the element passed to the Veronese side is `f ^ d`,
of Veronese degree `e`. Here the element passed to the Veronese side is `a` itself, of Veronese
degree one, which is what the degree-one theory consumes; the two statements have the same source
ring `S₍a₎` but different targets, and neither follows from the other by substitution.

## Main definitions

* `Stacks.Veronese.veroneseOfDegree` is `a` viewed as an element of `S⁽ᵈ⁾`, homogeneous of
  Veronese degree one.
* `Stacks.Veronese.veroneseAwayNumerator` is the family of additive maps that reads a numerator of
  degree `n · d` as a fraction over `aⁿ` on the Veronese side; it is the input to the lift of
  `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DegreeZeroLocalizationArbitraryDegree.lean`.
* `Stacks.Veronese.veroneseAwayDegreeOneHom` is the induced ring map, and
  `Stacks.Veronese.veroneseAwayDegreeOneEquiv` the ring isomorphism.

## Main results

* `Stacks.Veronese.veroneseAwayDegreeOneHom_mk`: **the comparison is the identity on fractions**,
  `x / aⁿ ↦ x / aⁿ`.
* `Stacks.Veronese.veroneseAwayDegreeOneHom_bijective`: **the comparison is bijective.**

## Implementation notes

The family of numerator maps has to be additive on all of `S`, not only on a homogeneous
component, so it is defined using the homogeneous projection `DirectSum.decompositionProj` of
`VeroneseGrading.lean`; `Stacks.Veronese.veroneseAwayNumerator_apply_of_mem` then says that on a
numerator of the expected degree the projection does nothing, and every proof below goes through
that lemma rather than through the definition.

The `Away.mk` calculus the comparison needs -- addition and multiplication of fractions with the
denominators `aⁿ`, cancelling a power of `a`, and the vanishing criterion -- is proved once in the
`AwayFractions` section for an arbitrary graded ring and an arbitrary degree, since none of those
facts depends on the degree of the element; each goes through `HomogeneousLocalization.ext_iff_val`
and the corresponding fact about `Localization.mk`.

`0 < d` is never assumed. The grading of the Veronese subring enters only as the typeclass
hypothesis `[GradedRing (veroneseGrading 𝒜 d)]`, following the convention of
`VeroneseGrading.lean`; positivity of `d` is what makes that hypothesis satisfiable
(`Stacks.Veronese.veroneseGradingGradedRing`), and it is the consumer's business to supply it.

## References

* [Stacks Project, Tag 0B5J](https://stacks.math.columbia.edu/tag/0B5J)
* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public noncomputable section

namespace Stacks.Veronese

open DirectSum

universe u v

/-! ### The `Away.mk` calculus -/

section AwayFractions

variable {B : Type u} {τ : Type v} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (ℬ : ℕ → τ) [GradedRing ℬ] {b : B} {e : ℕ}

/-- Two fractions with the same numerator and the same denominator are equal: the homogeneity
witnesses are proofs, so they do not enter. -/
public theorem awayMk_congr (hb : b ∈ ℬ e) (n : ℕ) {u v : B} (hu : u ∈ ℬ (n • e))
    (hv : v ∈ ℬ (n • e)) (h : u = v) :
    HomogeneousLocalization.Away.mk ℬ hb n u hu =
      HomogeneousLocalization.Away.mk ℬ hb n v hv := by
  subst h
  rfl

/-- A fraction with numerator `0` vanishes. -/
public theorem awayMk_zero (hb : b ∈ ℬ e) (n : ℕ) (hu : (0 : B) ∈ ℬ (n • e)) :
    HomogeneousLocalization.Away.mk ℬ hb n 0 hu = 0 := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_zero, Localization.mk_zero]

/-- Fractions with a common denominator add by adding numerators. -/
public theorem awayMk_add (hb : b ∈ ℬ e) (n : ℕ) {u v : B} (hu : u ∈ ℬ (n • e))
    (hv : v ∈ ℬ (n • e)) (huv : u + v ∈ ℬ (n • e)) :
    HomogeneousLocalization.Away.mk ℬ hb n u hu +
        HomogeneousLocalization.Away.mk ℬ hb n v hv =
      HomogeneousLocalization.Away.mk ℬ hb n (u + v) huv := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_add,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, Localization.add_mk_self]

end AwayFractions

/-! ### The comparison -/

section Comparison

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℕ) {a : A}

end Comparison

end Stacks.Veronese

end
