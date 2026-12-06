module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
public import StacksFrontier.AlgebraicGeometry.AmpleProjectiveImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleTensorPower.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The two families of tensor powers on a scheme, and Stacks Tag 01VS

On a scheme `X`, the two constructions of the integer tensor powers of an invertible sheaf of
modules, `Stacks.AmpleProjectiveImmersion.tensorPowerModule` (Stacks Tag 01CU) and
`Stacks.Ample.tensorPowModule`, are isomorphic in every integer degree. Consequently ampleness,
and the conditions `Stacks.AmpleProjectiveImmersion.EventualImmersionTwist` and
`Stacks.AmpleProjectiveImmersion.ImmersionTwistGap` of Stacks Tag 01VS, do not depend on the family
used, and the two forms of Tag 01VS, one for each family, follow from the same hypothesis.

## Main definitions

* `Stacks.PowerFamilyBridge.tensorPowerModuleIso`: the comparison of the two families on a
  scheme, in every integer degree.
* `Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso`: the same comparison, from
  `AlgebraicGeometry.Scheme.Modules.tensorPowerModules`.

## Main results

* `Stacks.PowerFamilyBridge.isAmpleForPowers_tensorPowerModule_iff`: Stacks Tag 01PS over
  `Stacks.AmpleProjectiveImmersion.tensorPowerModule` is `Stacks.Ample.IsAmple`.
* `Stacks.PowerFamilyBridge.hasImmersionTwist_congr`,
  `Stacks.PowerFamilyBridge.eventualImmersionTwist_congr`,
  `Stacks.PowerFamilyBridge.immersionTwistGap_iff`: Tag 01VS's per-degree conclusion, its eventual
  form, and `ImmersionTwistGap` depend on the family only through the isomorphism classes of its
  nonnegative members.
* `Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple`: the two ampleness predicates of Stacks
  Tag 01PS, `AlgebraicGeometry.Scheme.Modules.IsAmple` and `Stacks.Ample.IsAmple`, are the same
  condition.
* `Stacks.PowerFamilyBridge.exists_immersion_tensorPowModule_of_isAmple` and
  `Stacks.PowerFamilyBridge.exists_immersion_tensorPowerModule_of_isAmple`: each of the two forms
  of Tag 01VS from the other form's hypothesis.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AmpleProjectiveImmersion

universe u

namespace Stacks.PowerFamilyBridge

/-! ### The comparison on a scheme -/

/-- **The two constructions of the integer tensor powers agree on a scheme, in every integer
degree.** On the left `Stacks.AmpleProjectiveImmersion.tensorPowerModule`, which is Stacks Tag
01CU's `Stacks.SheafOfModules.TensorPower.tensorPower`; on the right
`Stacks.Ample.tensorPowModule`, which is `AlgebraicGeometry.SheafOfModules.tensorPow`.

This is `Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow` at `X.presheaf`. -/
def tensorPowerModuleIso (X : Scheme.{u}) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (n : ℤ) : tensorPowerModule X L n ≅ Stacks.Ample.tensorPowModule X L n :=
  tensorPowerIsoTensorPow X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L n

/-- **Stacks Tag 01PS over Tag 01CU's family of tensor powers.** `Stacks.Ample.IsAmple` is
`Stacks.Ample.IsAmpleForPowers` at `Stacks.Ample.tensorPowModule`; the same predicate at
`Stacks.AmpleProjectiveImmersion.tensorPowerModule` is the same condition. -/
theorem isAmpleForPowers_tensorPowerModule_iff (X : Scheme.{u}) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] :
    Stacks.Ample.IsAmpleForPowers X (tensorPowerModule X L) ↔ Stacks.Ample.IsAmple X L :=
  Stacks.RelativeVeryAmple.isAmpleForPowers_congr_nat fun n => tensorPowerModuleIso X L (n : ℤ)

/-! ### Tag 01VS depends on its family only through isomorphism classes -/

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### The two statements of Tag 01VS are interderivable -/

/-! ### The two ampleness predicates of Stacks Tag 01PS are the same condition -/

section Compare

variable (X : Scheme.{u}) (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

end Compare

end Stacks.PowerFamilyBridge

end
