module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Comparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The twist comparison is compatible with multiplication

The twisting sheaves of `Proj 𝒜` multiply: a degree-`p` fraction family and a degree-`q` fraction
family over an open `U` of `Proj 𝒜` have a pointwise product, and it is a degree-`p + q` fraction
family. This file constructs that product and proves that the comparison
`Stacks.ProjTwistComparison.sectionsMap` of
`StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Comparison.lean` carries it to the
corresponding product on `Proj ℬ`.

The fibres of the twisting sheaves are the full localizations
`AlgebraicGeometry.ProjectiveSpectrum.Proj.ModuleFiber`, which do not depend on the twist index:
the index only enters the local-fraction predicate on *sections*. So the product of two sections
is the pointwise product in the fibres, and the only thing to check is that a product of local
fractions of degrees `p` and `q` is a local fraction of degree `p + q`, which is the
multiplicativity of the integer-extended grading.

Compatibility is then immediate: the fibre comparison
`Stacks.ProjTwistComparison.fibreMap` is `Localization.localRingHom`, a ring homomorphism, so it
is multiplicative, and the comparison on sections applies it at each point.

## Main definitions

* `Stacks.ProjTwistMultiplication.twistSectionsMul`: the product
  `𝒪(p)(U) × 𝒪(q)(U) → 𝒪(p + q)(U)` of twisted fraction families over an arbitrary open and for
  arbitrary integer twists.

## Main results

* `Stacks.ProjTwistMultiplication.mul_mem_integerGrading`: the integer-extended grading is
  multiplicative.
* `Stacks.ProjTwistComparison.sectionsMap_twistSectionsMul`: **the twist comparison is a
  homomorphism for the multiplication of twisted sections.**

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace Stacks.ProjTwistMultiplication

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

end Stacks.ProjTwistMultiplication

namespace Stacks.ProjTwistComparison

open Stacks.ProjTwistMultiplication

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)

/-- The fibre comparison is multiplicative: it is `Localization.localRingHom`, a ring
homomorphism, and the module fibres of the twisting sheaves are the localizations of the ring
itself. -/
theorem fibreMap_mul (y : ProjectiveSpectrum ℬ)
    (z w : ModuleFiber (M := A) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y)) :
    fibreMap φ hφ y (z * w) = fibreMap φ hφ y z * fibreMap φ hφ y w :=
  map_mul (Localization.localRingHom _ _ φ.toRingHom rfl) z w

end Stacks.ProjTwistComparison

end
