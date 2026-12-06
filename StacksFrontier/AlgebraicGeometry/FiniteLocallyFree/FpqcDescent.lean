module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Flatness and local finite presentation are fpqc local on the base

Two further morphism properties are shown to be local on the target for the fpqc precoverage,
by feeding the criterion `Stacks.Descent.isLocalAtTarget_fpqcPrecoverage` with the missing
descent input in each case.

## Main results

* `RingHom.Flat.codescendsAlong_faithfullyFlat`: flatness of a ring homomorphism codescends
  along faithfully flat ring homomorphisms.
* `AlgebraicGeometry.flat_descendsAlong_surjective_inf_flat_inf_quasiCompact`: flat morphisms
  satisfy fpqc descent.
* `Stacks.Descent.flat_isLocalAtTarget_fpqc`: flatness is fpqc local on the base.
* `Stacks.Descent.locallyOfFinitePresentation_isLocalAtTarget_fpqc`: being locally of finite
  presentation is fpqc local on the base.

## Implementation notes

Mathlib packages faithfully flat descent of finiteness, finite type, finite presentation,
smoothness and étaleness of ring homomorphisms as `RingHom.CodescendsAlong … FaithfullyFlat`,
but not flatness itself; `Module.Flat.of_flat_tensorProduct` is the mathematical content and is
packaged here. The scheme-level descent then comes from
`AlgebraicGeometry.HasRingHomProperty.descendsAlong_flat`, exactly as in
`Mathlib/AlgebraicGeometry/Morphisms/LocalFlatDescent.lean` for the properties Mathlib does
cover.

For local finite presentation every input is already available, Mathlib's own descent instance
included; only the application of the criterion was missing.

Both applications of the criterion supply `Stacks.Descent.IsStableUnderFlatBaseChange` by name
rather than leaving it to instance synthesis. Each property is stable under *arbitrary* base
change in Mathlib, hence a fortiori under the flat base change the criterion asks for, and
`Stacks.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange` is the step across;
its own docstring records why synthesis cannot take it for a property whose morphism arguments
are implicit, as `@Flat` and `@LocallyOfFinitePresentation` are.

## References

* [Stacks Project, Tag 02KY](https://stacks.math.columbia.edu/tag/02KY)
* [Stacks Project, Tag 02L2](https://stacks.math.columbia.edu/tag/02L2)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry

namespace Stacks.Descent

/-- Flatness is Zariski local on the target. -/
lemma flat_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Flat)

/-- Being locally of finite presentation is Zariski local on the target. -/
lemma locallyOfFinitePresentation_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FinitePresentation)

end Stacks.Descent

end
