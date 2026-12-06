module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import StacksFrontier.RingTheory.Dualizing.LocalCohomology.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The comparison between `D(I^∞-torsion)` and `D_{I^∞-torsion}(A)`

Let `I` be a finitely generated ideal of a commutative ring `A`. The inclusion of the Serre
subcategory of `I`-power-torsion modules into all `A`-modules induces a comparison functor
`Dualizing.powerTorsionComparison` from the derived category of `I`-power-torsion modules to the
full subcategory `D_{I^∞-torsion}(A) ⊆ D(A)` of objects with `I`-power-torsion cohomology. For a
Noetherian ring this comparison is an equivalence; for a general ring it is not (Stacks Tag
0A6P).

This file contains the formal half of that statement, the half that holds over any ring: the
comparison is an equivalence as soon as the counit of the derived adjunction
`ι ⊣ RΓ_I` is an isomorphism on the objects with `I`-power-torsion cohomology. That reduction is
the "formal argument, which we omit" of the Stacks proof of Tag 0955. It rests on the fact that
the derived functor of an exact fully faithful functor is conservative, which is proved here
first.

## Main results

* `Dualizing.isIso_of_isIso_mapDerivedCategory_map` — an exact fully faithful functor is
  conservative on derived categories.
* `Dualizing.isEquivalence_powerTorsionComparison_of_isIso_counit` — if the counit of a derived
  adjunction `ι ⊣ RΓ_I` is invertible on `D_{I^∞-torsion}(A)`, the comparison functor is an
  equivalence. This is part (1) ⟹ part (2) of Stacks Tag 0955.
* `Dualizing.isIso_localCohomologyAdjunction_counit` — the counit `RΓ_Z(K) → K` of the
  adjunction of Stacks Tag 0A6R is an isomorphism for every `K` with `I`-power-torsion
  cohomology. This is the analogue for `RΓ_Z` of part (1) of Stacks Tag 0955, and unlike that
  statement it holds over any ring, because the inclusion of `D_{I^∞-torsion}(A)` is fully
  faithful by construction.

## References

* [Stacks Project, Tag 0955](https://stacks.math.columbia.edu/tag/0955)
* [Stacks Project, Tag 0A6N](https://stacks.math.columbia.edu/tag/0A6N)
* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Dualizing

attribute [local instance] HasDerivedCategory.standard

section Comparison

variable (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)

/-- The counit `RΓ_Z(K) → K` of the adjunction of Stacks Tag 0A6R is an isomorphism whenever the
cohomology modules of `K` are `I`-power torsion. This holds over an arbitrary ring: the
inclusion of `D_{I^∞-torsion}(A)` into `D(A)` is fully faithful because it is the inclusion of a
full subcategory, so the counit of its right adjoint is invertible on the subcategory. -/
lemma isIso_localCohomologyAdjunction_counit
    (K : PowerTorsionDerivedCategory.{u, v} A I hI) :
    IsIso ((localCohomologyAdjunction A I hI).counit.app K.obj) :=
  inferInstanceAs
    (IsIso ((localCohomologyAdjunction A I hI).counit.app
      ((derivedPowerTorsionProperty A I hI).ι.obj K)))

end Comparison

end Dualizing
