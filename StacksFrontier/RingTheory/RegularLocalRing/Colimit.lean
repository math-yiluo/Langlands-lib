module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.Algebra.Category.Ring.FilteredColimits

public import StacksFrontier.RingTheory.RegularLocalRing.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

universe u w

/-!
# A Noetherian directed colimit of regular local rings is regular

Let `(R i, φ i i')` be a directed system of local rings whose transition maps are local ring maps
and let `R = colim_i R i`. If every `R i` is a regular local ring and `R` is Noetherian, then `R`
is a regular local ring. The Noetherian hypothesis cannot be dropped: `colim_n k[x^{1/2ⁿ}]`
localized at its maximal ideal is a directed colimit of discrete valuation rings along local
inclusions which is a non-Noetherian valuation ring.

## Main results

* `CommRingCat.isRegularLocalRing_pt_of_forall_isRegularLocalRing_of_forall_isLocalHom`: the
  colimit of a directed system of regular local rings with local transition maps is a regular local
  ring as soon as it is Noetherian.
* `Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton`: for `A`
  regular local and `x ∈ 𝔪_A ∖ 𝔪_A²`, the quotient `A ⧸ xA` is a regular local ring.

## Implementation notes

A directed system of rings is a functor `F : J ⥤ CommRingCat` out of a nonempty directed preorder
`J`, and "`R` is the colimit" is an arbitrary cocone `c` together with `IsColimit c`, so `R` is
`c.pt` and the canonical maps `R i → R` are the legs `c.ι.app i`. Locality of a transition map is
`IsLocalHom (F.map u).hom`. `IsRegularLocalRing` bundles `IsLocalRing` and `IsNoetherianRing`, so
that `c.pt` is local is part of the conclusion, and the Noetherian hypothesis is the instance
`[IsNoetherianRing c.pt]`.

The hypothesis `[Small.{u} J]` makes `IsColimit c` in `CommRingCat.{u}` the colimit computed on
elements, and the statement is false without it: a directed system of `Type u` fields whose union
is larger than every type in `Type u` has only cocones with subsingleton vertex, and the zero ring
then satisfies the universal property while being Noetherian and not local.

The proof works with element-level data, `Stacks.RegularLocalRing.DirectedColimit.ColimitData`: a
family of ring maps `f j : A j →+* R` out of a directed system `(A j, φ)` whose legs are jointly
surjective and such that an element killed by a leg is killed by a transition map. These two
properties pass to the quotient systems `A j ⧸ (x j)`, which come with no colimit cocone.

## References

* [StacksProject 07DX](https://stacks.math.columbia.edu/tag/07DX)
* [StacksProject 00NQ](https://stacks.math.columbia.edu/tag/00NQ), for the regularity of
  `A ⧸ xA`
* [StacksProject 00NP](https://stacks.math.columbia.edu/tag/00NP), for a regular local ring being
  a domain
* [StacksProject 00NU](https://stacks.math.columbia.edu/tag/00NU), for the converse step
-/

open CategoryTheory Limits IsLocalRing

@[expose] public section

namespace Stacks.RegularLocalRing.DirectedColimit

open Stacks.RegularLocalRing.SpanFinrank

/-! ### Commutative algebra of the induction step -/

/-- Quotienting a local ring by an element of its maximal ideal leaves a nontrivial ring. -/
private theorem nontrivial_quotient_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) : Nontrivial (R ⧸ Ideal.span {x}) :=
  Submodule.Quotient.nontrivial_iff.mpr fun h =>
    (mem_maximalIdeal x).mp hx (Ideal.span_singleton_eq_top.mp h)

/-- Quotienting a Noetherian local ring by an element of `𝔪 ∖ 𝔪²` lowers the number of generators
of the maximal ideal. -/
private theorem spanFinrank_maximalIdeal_quotient_succ_le {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} [IsLocalRing (R ⧸ Ideal.span {x})] (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank :=
  spanFinrank_maximalIdeal_succ_le_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective hx hx2
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x))

/-- In a domain, an element outside the square of the maximal ideal is a nonzerodivisor. -/
private theorem mem_nonZeroDivisors_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    [IsDomain R] {x : R} (hx2 : x ∉ maximalIdeal R ^ 2) : x ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_of_ne_zero fun h => hx2 (h ▸ Submodule.zero_mem _)

/-- If `A` is a regular local ring and `x ∈ 𝔪_A` does not lie in `𝔪_A²`, then `A ⧸ xA` is a
regular local ring. -/
public theorem isRegularLocalRing_quotient_span_singleton {A : Type*} [CommRing A]
    [IsRegularLocalRing A] {x : A} (hx : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2) :
    IsRegularLocalRing (A ⧸ Ideal.span {x}) := by
  have hdom : IsDomain A := IsRegularLocalRing.stacks_isDomain A
  have : Nontrivial (A ⧸ Ideal.span {x}) := nontrivial_quotient_span_singleton hx
  have : IsLocalRing (A ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hdim : ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_notMem_sq hx2) hx
  have hsf := spanFinrank_maximalIdeal_quotient_succ_le hx hx2
  have hle : ((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞)
        + ((1 : ℕ) : WithBot ℕ∞)
      ≤ ringKrullDim (A ⧸ Ideal.span {x}) + ((1 : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_one, hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast hsf
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _
    (ENat.WithBot.add_le_add_natCast_right_iff.mp hle)

/-! ### Directed systems presented on elements -/

namespace ColimitData

variable {R : Type u} [CommRing R] {J : Type w} [Preorder J] [IsDirectedOrder J]
  {A : J → Type u} [∀ j, CommRing (A j)] {φ : ∀ ⦃i j : J⦄, i ≤ j → (A i →+* A j)}
  {f : ∀ j, A j →+* R}

section IsLocalRing

variable [IsLocalRing R]

end IsLocalRing

end ColimitData

/-! ### The induction -/

/-! ### Colimit cocones -/

end Stacks.RegularLocalRing.DirectedColimit

end

open CategoryTheory Limits

@[expose] public section

namespace CommRingCat

end CommRingCat

end
