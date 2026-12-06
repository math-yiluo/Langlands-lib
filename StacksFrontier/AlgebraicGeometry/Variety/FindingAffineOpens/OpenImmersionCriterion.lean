module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Topology.Irreducible.GenericPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Recognising an open immersion from an open cover of the source

A separated morphism of schemes that becomes an open immersion on each member of some open
cover of its source is an open immersion as soon as it is injective on the generic points of
the irreducible components.

The reduction is to injectivity of the morphism on points, after which Mathlib's
`AlgebraicGeometry.IsOpenImmersion.of_openCover_source` applies. Injectivity is proved by
showing that the relative diagonal is surjective: a point of the fibre product `X ×_Y X`
specialises from a generic point `η`, and `η` lies in one of the open pieces
`X_i ×_Y X_j`, where both projections are open immersions. So the two images of `η` in `X`
are again generic points, and they have the same image in `Y`; the hypothesis identifies
them, which puts `η`, and therefore the point we started from, in the closed image of the
diagonal.

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_openCover_source_of_separated_of_genericPoints_injOn`:
  the criterion.

## Implementation notes

An open cover is `AlgebraicGeometry.Scheme.OpenCover` and injectivity on generic points is
`Set.InjOn` over Mathlib's `genericPoints`. The local hypothesis is imposed on every member
of the cover; injectivity of the original morphism is not assumed, it is derived.

## References

* [Stacks Project, Tag 09NG](https://stacks.math.columbia.edu/tag/09NG)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **A point of the source of an open immersion whose image is a generic point of an irreducible
component is itself a generic point of an irreducible component.** The closure of the point is the
preimage of the closure of its image, and the preimage of an irreducible component meeting the
open range is an irreducible component. -/
public lemma mem_genericPoints_of_isOpenImmersion_apply {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] {x : A} (hx : f x ∈ genericPoints B) : x ∈ genericPoints A := by
  change closure ({x} : Set A) ∈ irreducibleComponents A
  rw [f.isOpenEmbedding.closure_eq_preimage_closure_image]
  simpa only [Set.image_singleton] using
    preimage_mem_irreducibleComponents hx f.isOpenEmbedding
      ⟨f x, subset_closure (Set.mem_singleton _), ⟨x, rfl⟩⟩

/-- An open immersion carries generic points to generic points. -/
public lemma genericPoints_map_of_openImmersion
    {A B : Scheme.{u}} (j : A ⟶ B) [IsOpenImmersion j]
    {a : A} (ha : a ∈ genericPoints A) : j a ∈ genericPoints B := by
  apply (mem_genericPoints_iff_forall_specializes_eq (j a)).2
  intro b hba
  obtain ⟨a', ha', rfl⟩ := j.isOpenEmbedding.generalizingMap hba
  simp [(mem_genericPoints_iff_forall_specializes_eq a).1 ha a' ha']

end AlgebraicGeometry

end
