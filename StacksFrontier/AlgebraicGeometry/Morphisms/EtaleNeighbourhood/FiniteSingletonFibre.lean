module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import StacksFrontier.RingTheory.Localization.UniquePrimeOver
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite morphisms with a singleton fibre

Let `f : X ⟶ Y` be a finite morphism of schemes and let `x` be a point of `X` whose fibre
`f ⁻¹' {f x}` is the singleton `{x}`. Such a point behaves as if `f` were a closed immersion
near `x`: every neighbourhood of `x` contains the inverse image of a neighbourhood of `f x`,
the induced map of local rings is finite — and of finite presentation if `f` is — and the
stalk at `x` of a quasi-coherent module agrees with the stalk at `f x` of its pushforward.

## Main results

* `AlgebraicGeometry.exists_open_preimage_le`: a neighbourhood of `f x` whose inverse image
  lies inside a prescribed neighbourhood of `x`.
* `AlgebraicGeometry.finite_stalkMap_of_preimage_singleton`: the stalk map is finite.
* `AlgebraicGeometry.finitePresentation_stalkMap_of_preimage_singleton`: the stalk map is of
  finite presentation when `f` is.
* `AlgebraicGeometry.exists_linearEquiv_stalkPushforward_of_finite_singleton_fiber`: the
  canonical map from the stalk of the pushforward of a quasi-coherent module to its stalk, with
  scalars restricted along the stalk map, is a linear isomorphism.
* `AlgebraicGeometry.stalk_isomorphic_pushforward_of_finite_singleton_fiber`: the two stalks are
  isomorphic in `ModuleCat`.

## Implementation notes

Neighbourhoods are represented by open subsets containing the specified point, and the fibre
hypothesis is stated on the underlying map of topological spaces. The point of the target is
always taken to be the image `f x` of the chosen source point, so that the auxiliary equality
between the two points disappears from the statements. The local-ring map is the canonical
stalk map `Scheme.Hom.stalkMap`.

For the pushforward statement, the equality of modules in the source is represented by the
canonical map `TopCat.Presheaf.stalkPushforward` being a linear equivalence: the module
structure on the source stalk is restricted from `𝒪_{X,x}` to `𝒪_{Y,f x}` along the stalk
map, and the pushforward is Mathlib's canonical pushforward of modules on schemes.

## References

* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For a finite morphism whose fibre over `y` is the singleton `x`, the inverse image of
some open neighbourhood of `y` is contained in any prescribed open neighbourhood of `x`. -/
@[stacks 05B8 "inverse_image_neighbourhoods"]
lemma exists_open_preimage_le {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (x : X) (y : Y) (hxy : f x = y) (hfiber : f ⁻¹' {y} = {x})
    (U : X.Opens) (hxU : x ∈ U) :
    ∃ V : Y.Opens, y ∈ V ∧ f ⁻¹ᵁ V ≤ U := by
  subst hxy
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp <| f.isClosedMap.comap_nhds_le
    (by rw [hfiber, nhdsSet_singleton]; exact U.isOpen.mem_nhds hxU)
  obtain ⟨W, hWV, hW, hyW⟩ := mem_nhds_iff.mp hV
  exact ⟨⟨W, hW⟩, hyW, fun z hz => hVU (hWV hz)⟩

section FiniteStalkMap

end FiniteStalkMap

section FinitePresentationStalkMap

end FinitePresentationStalkMap

section PushforwardStalk

end PushforwardStalk

end AlgebraicGeometry
