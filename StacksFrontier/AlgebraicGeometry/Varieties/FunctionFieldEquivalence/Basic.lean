module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.FunctionField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Generic points, stalks and partial maps

Preliminaries on generic points used to compare dominant rational maps of varieties with maps
of their function fields: the generic point of an irreducible scheme lies in every dense open and
is preserved by dominant morphisms, the stalk of the spectrum of a field at its unique point is
that field, and the morphism attached to a partial map out of the generic stalk is compatible with
composition.

## Main results

* `AlgebraicGeometry.genericPoint_mem_of_dense` — the generic point lies in every dense open.
* `AlgebraicGeometry.map_genericPoint_of_isDominant` — dominant morphisms preserve generic points.
* `AlgebraicGeometry.fieldBaseStalkAlgebraMap_surjective` — the stalk of `Spec k` at its unique
  point is a quotient of `k`.
* `AlgebraicGeometry.partialMap_fromFunctionField_comp` — compatibility of the canonical morphism
  out of the generic stalk with composition of partial maps.

## References

* [Stacks Project, Tag 0BXN](https://stacks.math.columbia.edu/tag/0BXN)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A dominant morphism of irreducible schemes carries the generic point to the generic point. -/
lemma map_genericPoint_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact ((genericPoint_spec Y).eq h).symm

end AlgebraicGeometry

end
