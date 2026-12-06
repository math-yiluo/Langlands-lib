module

public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FlatLocus
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Openness of the flat locus over a locally Noetherian scheme

For a morphism locally of finite type over a locally Noetherian scheme, the relative flat locus
of a coherent module is open.

## Main results

* `AlgebraicGeometry.isOpen_setOf_coherent_flatOverAt`: the relative flat locus of a coherent
  module is open.

## Implementation notes

Flatness at a point is the stalkwise predicate `AlgebraicGeometry.IsFlatOverAt`.

## References

* [Stacks Project, Tag 0255](https://stacks.math.columbia.edu/tag/0255)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The relative flat locus of a coherent module over a locally Noetherian base is open. -/
theorem isOpen_setOf_coherent_flatOverAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsCoherent] :
    IsOpen {x : X | IsFlatOverAt f.toLRSHom.toShHom F x} := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have : F.IsFinitePresentation :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' F
  exact isOpen_setOf_flatOverAt f F

end AlgebraicGeometry
