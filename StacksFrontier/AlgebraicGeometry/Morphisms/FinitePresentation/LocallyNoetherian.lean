module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite presentation over locally Noetherian schemes

Over a locally Noetherian base, a morphism locally of finite type is locally of finite
presentation, and a morphism of finite type is of finite presentation.

## Main results

* `AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType`
  upgrades local finite type to local finite presentation over a locally Noetherian scheme.
* `AlgebraicGeometry.finitePresentation_of_finiteType` upgrades finite type to finite
  presentation over a locally Noetherian scheme.

## Implementation notes

The first part is Mathlib's instance between its morphism-property typeclasses. In the second
part, finite type is represented by `LocallyOfFiniteType` and `QuasiCompact`.

## References

* [Stacks Project, Tag 01TX](https://stacks.math.columbia.edu/tag/01TX)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory LocallyOfFiniteType

universe u

/-- **Stacks Project, Tag 01TX, part (2).** A morphism of finite type over a locally Noetherian
scheme is of finite presentation. -/
@[stacks 01TX "part (2)"]
theorem finitePresentation_of_finiteType {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] [QuasiCompact f] :
    AlgebraicGeometry.FinitePresentation f :=
  ⟨inferInstance, inferInstance, by
    let _ := isLocallyNoetherian f; infer_instance⟩

end AlgebraicGeometry
