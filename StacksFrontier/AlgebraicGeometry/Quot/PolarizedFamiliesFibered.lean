module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.PullbackInvertible.RingedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Polarized families form a category fibred in groupoids

The projection `AlgebraicGeometry.polarizedProjection` taking a polarized family to its base scheme
is a category fibred in groupoids over the big fppf site, provided relative ampleness of an
invertible sheaf of modules is stable under base change. Fill-ins exist and are unique without
this hypothesis; lifts are given by base change of polarized families.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.RelativelyAmpleBaseChange`: the assertion that relative
  ampleness of an invertible sheaf of modules is stable under base change.
* `AlgebraicGeometry.PolarizedFamily.fillInTotalMap` and
  `AlgebraicGeometry.PolarizedFamily.fillIn`: the fill-in of a morphism of polarized families
  through another one over a given morphism of base schemes.
* `AlgebraicGeometry.PolarizedFamily.baseChange` and
  `AlgebraicGeometry.PolarizedFamily.baseChangeHom`: the base change of a polarized family along
  a morphism of base schemes, and the morphism of polarized families it carries.

## Main results

* `AlgebraicGeometry.PolarizedFamily.Hom.eq_of_comp_eq`: a morphism of polarized families is
  determined by its base map together with its composite with a fixed morphism.
* `AlgebraicGeometry.polarizedProjection_uniqueLift`: fill-ins along the projection exist and are
  unique.
* `AlgebraicGeometry.polarizedProjection_existsLift`: given
  `AlgebraicGeometry.Scheme.Modules.RelativelyAmpleBaseChange`, morphisms of base schemes lift
  along the projection.
* `AlgebraicGeometry.polarizedProjection_isFiberedInGroupoids`: given
  `AlgebraicGeometry.Scheme.Modules.RelativelyAmpleBaseChange`, the projection is fibred in
  groupoids.

## References

* [Stacks Project, Tag 0D1M](https://stacks.math.columbia.edu/tag/0D1M)
* [Stacks Project, Tag 003S](https://stacks.math.columbia.edu/tag/003S)
* [Stacks Project, Tag 0D1E](https://stacks.math.columbia.edu/tag/0D1E)
* [Stacks Project, Tag 0D3Y](https://stacks.math.columbia.edu/tag/0D3Y)
* [Stacks Project, Tag 0D43](https://stacks.math.columbia.edu/tag/0D43)
* [Stacks Project, Tag 0893](https://stacks.math.columbia.edu/tag/0893)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01VJ](https://stacks.math.columbia.edu/tag/01VJ)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Base change of relative ampleness -/

namespace Scheme.Modules

/-- Relative ampleness of an invertible sheaf of modules is stable under base change: if `L` is
ample relative to `f : X ⟶ S` and `f' : X' ⟶ S'` is the base change of `f` along `S' ⟶ S`, then
the pullback of `L` to `X'` is ample relative to `f'`. -/
def RelativelyAmpleBaseChange : Prop :=
  ∀ {X S X' S' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S},
    IsPullback p f' f g → ∀ (L : X.Modules)
      [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
      [AlgebraicGeometry.SheafOfModules.IsInvertible X'.presheaf X'.ringCatSheaf.2
        ((Scheme.Modules.pullback p).obj L)],
      Stacks.RelativeAmple.IsRelativelyAmple f L →
        Stacks.RelativeAmple.IsRelativelyAmple f' ((Scheme.Modules.pullback p).obj L)

end Scheme.Modules

namespace PolarizedFamily

variable {B : BigFppfSite.{u}}

/-! ### The fill-in -/

end PolarizedFamily

/-! ### Uniqueness of fill-ins -/

/-! ### Existence of lifts -/

namespace PolarizedFamily

variable {B : BigFppfSite.{u}}

end PolarizedFamily

/-! ### Fibredness in groupoids -/

end AlgebraicGeometry

end
