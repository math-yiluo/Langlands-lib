module

public import StacksFrontier.RingTheory.Catenary.Basic
public import StacksFrontier.Topology.Dimension.CatenaryAdditive
public import Mathlib.Tactic.CrossRefAttribute
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
import StacksFrontier.Topology.Dimension.CatenaryOfDimensionFunction
import StacksFrontier.Topology.Dimension.DimensionFunction
import StacksFrontier.Topology.Noetherian.CatenaryOpenCovering

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Comparing the catenary predicates, and localization

This repository carries two formulations of catenarity for a commutative ring. `Ring.IsCatenary`
asks, for each pair of primes `p ≤ q`, that the chains of primes from `p` to `q` be of bounded
length and that the saturated ones all have one common length. `IsUniversallyCatenary` is phrased
instead through the topological predicate `IrreducibleClosedsCodim.IsCatenarySpace`, which asks
that for each pair of irreducible closed subsets `Y ⊆ Y'` the codimension `topCodim Y Y'` be
finite and that every maximal chain realize it.

The two agree, and this module proves it. The comparison runs through
`Catenary.IsCatenaryOrder`, the order-theoretic form of the condition: a bound on the lengths of
chains plus equality of the lengths of saturated chains. Over `IrreducibleCloseds X` the bound is
exactly finiteness of `topCodim`, and the common saturated length is then forced to equal it.

The payoff is that localization-stability, already available for the topological predicate, holds
for `Ring.IsUniversallyCatenary` as well.

## Main results

* `Ring.isCatenary_iff_isCatenarySpace_primeSpectrum` — `Ring.IsCatenary R` is catenarity of the
  topological space `Spec R`.
* `Ring.isUniversallyCatenary_iff_isUniversallyCatenary` — the two universal-catenarity
  predicates agree.
* `Ring.isUniversallyCatenaryNoetherian_iff_isNoetherianRing_and_isUniversallyCatenary` —
  universal
  catenarity in the sense of Stacks 00NL, compared with the topological predicate.
* `Ring.IsUniversallyCatenary.localization` — a localization of a Noetherian universally catenary
  ring is universally catenary.
* `Ring.isCatenary_and_isUniversallyCatenary_of_isLocalization` — Stacks 00NJ: any localization of
  a catenary ring is catenary, and any localization of a Noetherian universally catenary ring is
  Noetherian and universally catenary.

## References

* [Stacks Project, Tag 00NI](https://stacks.math.columbia.edu/tag/00NI)
* [Stacks Project, Tag 00NJ](https://stacks.math.columbia.edu/tag/00NJ)
* [Stacks Project, Tag 00NL](https://stacks.math.columbia.edu/tag/00NL)
* [Stacks Project, Tag 02I1](https://stacks.math.columbia.edu/tag/02I1)
* [Stacks Project, Tag 02IH](https://stacks.math.columbia.edu/tag/02IH)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace IrreducibleClosedsCodim

end IrreducibleClosedsCodim

namespace Catenary

end Catenary

namespace Ring

/-- A catenary ring has catenary poset of primes: the two conditions differ only in that
`Ring.IsCatenary` presents a saturated chain as an `LTSeries` all of whose steps cover, and
`Catenary.IsCatenaryOrder` presents it as a `RelSeries` for `⋖`. -/
theorem IsCatenary.isCatenaryOrder {R : Type u} [CommRing R] (hR : IsCatenary R) :
    Catenary.IsCatenaryOrder (PrimeSpectrum R) := by
  intro p q hpq
  obtain ⟨hbound, n, hn⟩ := hR p q hpq
  refine ⟨hbound, ?_⟩
  intro s t hs ht hs' ht'
  let s' : LTSeries (PrimeSpectrum R) := ⟨s.length, s.toFun, fun i => (s.step i).lt⟩
  let t' : LTSeries (PrimeSpectrum R) := ⟨t.length, t.toFun, fun i => (t.step i).lt⟩
  exact (hn s' hs ht s.step).trans (hn t' hs' ht' t.step).symm

end Ring
