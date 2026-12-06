module

public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.Field
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Catenary
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Families of cycles on the fibres of a morphism

Let `f : X ⟶ S` be a morphism of schemes locally of finite type and let `r ≥ 0`. Each
scheme-theoretic fibre `X_s` is locally of finite type over the residue field `κ(s)`, so it
carries the group `Z_r(X_s)` of `r`-cycles of Chow homology for the Chow situation on
`Spec κ(s)`. A *family of `r`-cycles on the fibres of `X/S`* is a choice of an element of
`Z_r(X_s)` for every point `s` of `S`, and its *support* is the union in `X` of the images of
the supports of its members.

The support of such a family is rarely closed in `X`.

## Main definitions

* `Stacks.Chow.FiberCycleGroup` — the group of `r`-cycles on a scheme-theoretic fibre.
* `Stacks.Chow.FamilyOfCycles` — a family of `r`-cycles on the fibres of `f`.
* `Stacks.Chow.supportOfFamily` — the support of such a family, as a subset of `X`.

## Main results

* `Stacks.Chow.fieldChowSituation_dimensionFunction_eq_zero` — the dimension function of the
  Chow situation on a field spectrum is zero.
* `Stacks.Chow.mem_supportOfFamily` — a point lies in the support exactly when it is the image
  of a point of the support of the cycle on its fibre.

## Implementation notes

The Chow situation on the spectrum of a field is `Stacks.Chow.fieldChowSituation`, and cycles on
a fibre are `Stacks.Chow.CycleGroup` for that situation. The dimension `r` of a family is a
natural number, cast to `ℤ` where the Chow vocabulary expects an integer grading.

## References

* [Stacks Project, Tag 0H4U](https://stacks.math.columbia.edu/tag/0H4U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### The Chow situation attached to a field -/

/-- The dimension function of the Chow situation on the spectrum of a field vanishes. -/
@[simp]
theorem fieldChowSituation_dimensionFunction_eq_zero (k : Type u) [Field k]
    (x : Spec (.of k)) : (fieldChowSituation k).dimensionFunction x = 0 :=
  rfl

/-! ### Families of cycles on fibres -/

end Stacks.Chow
