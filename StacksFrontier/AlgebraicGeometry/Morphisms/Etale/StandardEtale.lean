module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Tactic.ENatToNat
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
public import Std.Tactic.BVDecide.Normalize.Prop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Standard étale morphisms of affine schemes

A morphism between affine schemes is standard étale when its contravariant map on global sections
is a standard étale ring map. An étale morphism is, near each point of its source and over any
prescribed affine neighbourhood of the image, standard étale.

## Main definitions

* `AlgebraicGeometry.IsStandardEtale` is the predicate that an affine-scheme morphism is standard
  étale.

## Main results

* `AlgebraicGeometry.isStandardEtale_iff_exists_specMap_isomorphisms` identifies the definition
  with an explicit commuting presentation by a `Spec.map` of the canonical standard étale ring
  map.
* `AlgebraicGeometry.etaleAt_iff_exists_isStandardEtale_restrict` characterizes étaleness at a
  point by a standard étale restriction over a prescribed affine neighbourhood of its image.

## Implementation notes

Affine schemes are canonically isomorphic to the spectra of their rings of global sections. Thus
the predicate uses Mathlib's `Algebra.IsStandardEtale` for the algebra structure induced by the
map on global sections. The characterization theorem identifies the target with the spectrum of
its global sections and the source with the spectrum of a `StandardEtalePair` algebra.

Open subschemes are represented by `AlgebraicGeometry.Scheme.Opens.toScheme`, and the induced
morphism between two open subschemes is `AlgebraicGeometry.Scheme.Hom.resLE`. The witnesses that
the opens are affine supply the instances required by the standard étale predicate. Transporting
the predicate from the sections over an open to the global sections of the corresponding open
subscheme is isolated in `AlgebraicGeometry.isStandardEtale_sections_congr`, which keeps the
transport along the two `eqToHom`s separate from the shrinking argument.

## References

* [Stacks Project, Tag 02GI](https://stacks.math.columbia.edu/tag/02GI)
* [Stacks Project, Tag 02GT](https://stacks.math.columbia.edu/tag/02GT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace AlgebraicGeometry

private alias etale_resLE_of_etale_appLE := etale_resLE_of_appLE_etale

end AlgebraicGeometry
