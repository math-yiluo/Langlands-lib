module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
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
public import Mathlib.CategoryTheory.Sites.Limits
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Ringed topoi

A ringed topos is a site together with an ordinary sheaf of commutative rings on it, that
is, an object of `Sheaf J CommRingCat`. Its underlying topos of sheaves of sets is
`Sheaf J (Type w)`, and forgetting the ring operations of the structure sheaf is
composition with the forgetful functor.

## Main definitions

* `AlgebraicGeometry.RingedTopos`: a site together with its structure sheaf of commutative
  rings.
* `AlgebraicGeometry.RingedTopos.Topos`: the underlying topos of sheaves of sets.
* `AlgebraicGeometry.RingedTopos.forgetRing`: the functor forgetting the ring operations of
  a sheaf of commutative rings on the site.

## Implementation notes

The site and the universe of the values of the structure sheaf are independent, so a
`RingedTopos` carries three universe parameters: the morphisms and the objects of the site,
and the sections of the structure sheaf.

## References

* [Stacks, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace AlgebraicGeometry

/-- A site with a sheaf of commutative rings. -/
@[stacks 01D3 "part (1): ringed topoi"]
structure RingedTopos.{v₁, u₁, w₁} where
  /-- The category of the site. -/
  C : Type u₁
  /-- Morphisms in the site. -/
  [category : Category.{v₁} C]
  /-- The topology of the site. -/
  J : GrothendieckTopology C
  /-- The structure sheaf and its commutative ring operations. -/
  O : Sheaf J CommRingCat.{w₁}

attribute [instance] RingedTopos.category

namespace RingedTopos

end RingedTopos

end AlgebraicGeometry
