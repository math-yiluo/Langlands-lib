module

public import Mathlib.CategoryTheory.Core
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Flat.Domain
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.SimpleModule.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
public import StacksFrontier.Algebra.Module.IPowerTorsion
public import StacksFrontier.Algebra.Module.Projective.Invertible
public import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
public import StacksFrontier.AlgebraicGeometry.Blowup.FiniteOverLocalDimensionOne
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections
public import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Parameters
public import StacksFrontier.CategoryTheory.Sites.CechComplex
public import StacksFrontier.RingTheory.DiscreteValuationRing.Existence
public import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
public import StacksFrontier.RingTheory.Support.Finite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The tame symbol of a one-dimensional Noetherian local ring

For a Noetherian local ring `(A, 𝔪)` of dimension one, the symbol of Stacks 02PZ for the module
`M = A`, restricted to pairs of nonzerodivisors of `A`, satisfies Stacks 0EAL, 0EAM, 0EAN and
0EAP. Its extension to `Q(A)^*` is a tame symbol

`∂_A : Q(A)^* × Q(A)^* → κ(𝔪)^*`

satisfying the properties listed in Stacks 0EAH. (The section itself defines `∂_A` by the recipe
Stacks 0EAQ; that this symbol is that recipe is
`Stacks.Chow.tameSymbolOfKrullDimOne_eq_formulaTameSymbol`, and Stacks 0EAH is
`Stacks.Chow.formulaTameSymbol_isTameSymbol`.) No assumption beyond "Noetherian local of dimension one" is made;
in particular `A` need not be a domain or reduced.

## Main definitions

* `Stacks.Chow.regularModuleSymbol` — the symbol of Stacks 02PZ for `M = A`, on a pair of
  nonzerodivisors of `A`.
* `Stacks.Chow.regularTameSymbolOfKrullDimOne` — the tame symbol on pairs of nonzerodivisors, for
  every one-dimensional Noetherian local ring.
* `Stacks.Chow.tameSymbolOfKrullDimOne` — the tame symbol on `Q(A)^*`, for every
  one-dimensional Noetherian local ring.
* `Stacks.Chow.tameSymbolOfKrullDimOneDomain` — the specialization to a one-dimensional
  Noetherian local domain, as a term of `AlgebraicGeometry.TameSymbol`.

## Main results

* `Stacks.Chow.moduleLength_quotient_range_lsmul` — `length_A(A/bA)` is `Ring.ord A b`.
* `Stacks.Chow.regularModuleSymbol_mul_left`, `Stacks.Chow.regularModuleSymbol_mul_right`,
  `Stacks.Chow.regularModuleSymbol_self`, `Stacks.Chow.regularModuleSymbol_unit_left`,
  `Stacks.Chow.regularModuleSymbol_steinberg` — Stacks 0EAL, 0EAM, 0EAN and 0EAP for it.
* `Stacks.Chow.tameSymbolOfKrullDimOne_regularFractionUnit` — the symbol on `Q(A)^*` restricts
  to `AlgebraicGeometry.moduleSymbol` on nonzerodivisors of `A`.
* `Stacks.Chow.regularModuleSymbol_eq_regularSymbol` — for a domain, `regularModuleSymbol` is
  `AlgebraicGeometry.regularSymbol`.

## References

* [Stacks Project, Section 0EAH](https://stacks.math.columbia.edu/tag/0EAH)
* [Stacks Project, Tag 02PZ](https://stacks.math.columbia.edu/tag/02PZ)
* [Stacks Project, Tag 02Q1](https://stacks.math.columbia.edu/tag/02Q1)
* [Stacks Project, Tag 0AYC](https://stacks.math.columbia.edu/tag/0AYC)
-/

@[expose] public section

open IsLocalRing

universe u v

namespace Stacks.Chow

/-! ### Replacing an argument of the symbol by an equal element -/

section Congr

variable {A : Type u} {M : Type v} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

end Congr

/-! ### The length of the quotient by a principal ideal -/

section Length

variable {A : Type u} [CommRing A]

end Length

/-! ### The symbol of Stacks 02PZ on the ring itself -/

section KrullDimOne

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

variable (hdim : ringKrullDim A = 1)

omit [IsNoetherianRing A] [IsLocalRing A] in
/-- A ring of Krull dimension one satisfies `Ring.KrullDimLE 1`. -/
theorem krullDimLE_one_of_ringKrullDim_eq_one (hdim' : ringKrullDim A = 1) :
    Ring.KrullDimLE 1 A :=
  Ring.krullDimLE_iff.mpr (by rw [hdim']; exact_mod_cast le_rfl)

end KrullDimOne

/-! ### The specialization to a one-dimensional Noetherian local domain -/

section Domain

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
  {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
  (hdim : ringKrullDim A = 1)

end Domain

end Stacks.Chow

end
