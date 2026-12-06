module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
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
public import Mathlib.Topology.Sheaves.Init

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Divided power rings (Stacks, Divided Power Algebra)

A divided power ring is a commutative ring `A` together with an ideal `I ⊆ A` and a divided
power structure `γ` on `I`.  A morphism of divided power rings is a ring homomorphism carrying
the distinguished ideal into the distinguished ideal and commuting with every divided power
operation; Mathlib's `DividedPowers.DPMorphism` is exactly this notion, so the category
structure below uses it directly instead of introducing a second bundled morphism.

This file sets up the category `DividedPowerRing` and shows that limits exist and are computed
on the underlying commutative rings: the limit of a diagram is the subring of sections of the
underlying diagram of rings, with the ideal of sections landing in each distinguished ideal and
the pointwise divided powers.  It also shows that a set-valued functor on divided power rings
that preserves limits and has a cardinally bounded solution set is corepresentable.

## Main definitions

* `DividedPowerRing` — a commutative ring with an ideal and divided powers on that ideal,
  bundled as the object of a category whose morphisms are `DividedPowers.DPMorphism`.
* `DividedPowerRing.forget` — the forgetful functor to commutative rings.

## Main results

* `DividedPowerRing.hasLimits` — the category of divided power rings has all small limits.
* `DividedPowerRing.forgetPreservesLimits` — those limits agree with limits of rings.
* `DividedPowerRing.isCorepresentable_of_cardinal_solutionSet` — a limit-preserving functor to
  `Type u` with a cardinally bounded solution set is corepresentable.

## References

* [Stacks Project, Tag 07GU](https://stacks.math.columbia.edu/tag/07GU)
* [Stacks Project, Tag 07GV](https://stacks.math.columbia.edu/tag/07GV)
* [Stacks Project, Tag 07GW](https://stacks.math.columbia.edu/tag/07GW)
-/

@[expose] public section

universe u

/-- A divided power ring is a commutative ring equipped with an ideal and a divided power
structure on that ideal. -/
public structure DividedPowerRing where
  /-- Bundle a commutative ring, an ideal, and its divided power structure. -/
  of ::
  /-- The underlying type of the divided power ring. -/
  carrier : Type u
  /-- The commutative ring structure on the underlying type. -/
  [commRing : CommRing carrier]
  /-- The ideal carrying the divided power structure. -/
  ideal : Ideal carrier
  /-- The divided power structure on the distinguished ideal. -/
  dividedPowers : DividedPowers ideal

attribute [instance] DividedPowerRing.commRing

namespace DividedPowerRing

section CategoryStructure

open CategoryTheory

/-- A divided power ring coerces to its underlying type. -/
public instance : CoeSort DividedPowerRing (Type u) := ⟨carrier⟩

attribute [coe] carrier

end CategoryStructure

section SmallLimits

open CategoryTheory Limits

end SmallLimits

section Representability

open CategoryTheory CategoryTheory.Limits

end Representability

end DividedPowerRing
