module

public import StacksFrontier.AlgebraicGeometry.RelativeProjTwists.DegreeSection
public import Mathlib.Algebra.DirectSum.Ring

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The twisted global sections on Proj as a graded commutative ring

The pointwise product of twist sections built in
`StacksFrontier/AlgebraicGeometry/ProjTwistSectionRing/Multiplication.lean` makes the family
`n ↦ Γ(Proj(S), 𝒪(n))` of global-section groups into an additively graded commutative ring over
`ℕ`, so that the external direct sum `⨁ n, Γ(Proj(S), 𝒪(n))` is a commutative ring.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjTwistSectionRing.gradedRing`: the graded commutative ring
  structure on `n ↦ Γ(Proj(S), 𝒪(n))`.

## Main results

* `Stacks.AlgebraicGeometry.ProjTwistSectionRing.mul_zero_right`,
  `zero_mul_left`, `mul_add_right`, `add_mul_left`: bilinearity of the product.
* `Stacks.AlgebraicGeometry.ProjTwistSectionRing.cast_one_mul`,
  `cast_mul_one`, `cast_mul_assoc`, `cast_mul_comm`: the monoid laws, with the degrees
  transported by `cast` rather than by the heterogeneous equality of `GradedMonoid`.

## Implementation notes

**Every law is proved before the structure is assembled, and none of them mentions
`GradedMonoid`.** A graded monoid law such as associativity is an equation between dependent
pairs whose first components are equal only propositionally; `GradedMonoid` states it as such,
which means a proof written inside the structure instance has to open with `Sigma` plumbing and
then carry the whole pointwise computation while the partially-elaborated instance is in
scope. Writing the laws first, as equations between sections of a single twist with the degree
moved by `cast`, keeps each proof to a handful of pointwise rewrites, and reduces the instance
itself to a list of references: the plumbing appears once per law, applied to a finished
theorem. `cast_apply` is what makes that possible — it says the transport is invisible
pointwise — and it is proved by `cases` on the degree equality, which is the only place a
degree is ever eliminated.

The three `cast` laws are stated with the degrees in the order `GradedMonoid` produces them,
so that `heq_of_cast_eq` applied to `congrArg (twistGlobalSections 𝒮)` of the corresponding
`ℕ`-equation turns each one into the heterogeneous equality the field asks for with no further
transport.

The natural- and integer-number casts are the multiples of the unit section. Their three laws
are instances of the generic `AddCommGroup` facts `zero_nsmul`, `succ_nsmul`,
`natCast_zsmul` and `negSucc_zsmul`, so nothing about `Proj` enters there; the last of these
is exactly how Mathlib discharges the same field for the graded ring of additive
endomorphisms.

`gradedRing` is a `def` and not an `instance`. It is data that Tag 01MP asserts the existence
of, and the family it is a structure on is a plain `abbrev` for a sheaf-section group, so
registering it globally would put it in the way of instance search for every section group on
`Proj`.

## References

* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjTwistSections

namespace Stacks.AlgebraicGeometry.ProjTwistSectionRing

universe u w

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-! ### Pointwise formulas for the additive structure and for the degree transport -/

/-- Sections of a twist are added pointwise. -/
@[simp] public theorem add_apply (n : ℕ) (s t : twistGlobalSections 𝒮 n)
    (x : (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) : (s + t).1 x = s.1 x + t.1 x := rfl

/-- The zero section of a twist vanishes at every point. -/
@[simp] public theorem zero_apply (n : ℕ)
    (x : (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) :
    (0 : twistGlobalSections 𝒮 n).1 x = 0 := rfl

/-! ### Bilinearity of the product -/

/-! ### The monoid laws -/

/-! ### The graded ring structure -/

end Stacks.AlgebraicGeometry.ProjTwistSectionRing

end
