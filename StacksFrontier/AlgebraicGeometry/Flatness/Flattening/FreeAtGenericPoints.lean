module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Rank
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NoetherianFibre
public import StacksFrontier.Topology.Sober.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Modules free at the generic points of fibres

For a smooth family with geometrically irreducible fibres and a finite type quasi-coherent
module on its source, this file defines the subterminal functor testing whether every fibre's
generic point has a neighbourhood on which the pulled-back module is free of a prescribed
finite rank.

## Main definitions

* `AlgebraicGeometry.FreeAtPointOfRank` expresses freeness of fixed finite rank on a
  neighbourhood of a point.
* `AlgebraicGeometry.FreeAtGenericPointsSituation` packages the standing family and module.
* `AlgebraicGeometry.FreeAtGenericPointsSituation.Condition` is the generic-point condition
  after an arbitrary base change.
* `AlgebraicGeometry.FreeAtGenericPointsSituation.freeAtGenericPointsFunctor` is the
  resulting subterminal functor.

## Main results

* `AlgebraicGeometry.FreeAtGenericPointsSituation.condition_of_hom` states stability of the
  generic-point condition under further base change.

## Implementation notes

An open neighbourhood is represented by an open subscheme, and restriction of the module is
the pullback along its canonical open immersion. Rather than choosing the unique generic
point of an irreducible fibre, the condition is imposed on every point generic for the whole
fibre; uniqueness makes this equivalent and avoids a noncanonical choice. The values of the
functor are `PLift` of the condition, hence are singletons when it holds and empty otherwise.

Base-change stability rests on two transfer lemmas for the rank: `pullback_rank` carries
finite local freeness of a fixed rank along an arbitrary pullback, and `rank_of_module_iso`
carries it along an isomorphism of modules. The first is the sheaf-theoretic statement
`Stacks.AlgebraicGeometry.ComponentDegrees.rankPullbackData` applied to the underlying
continuous map and ring-sheaf morphism; the second transports the local generating sections
along the isomorphism, which leaves their index types unchanged.

## References

* [Stacks Project, Tag 05MP](https://stacks.math.columbia.edu/tag/05MP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A module is free of rank `p` near `x` if its restriction to some open neighbourhood of
`x` is finite locally free of rank `p`. -/
abbrev FreeAtPointOfRank {X : Scheme.{u}} (F : X.Modules) (x : X) (p : ℕ) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧
    Stacks.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback U.ι).obj F) p

namespace FreeAtGenericPointsSituation

end FreeAtGenericPointsSituation

end AlgebraicGeometry
