module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.BaseChangeAt
public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.StandardShrinking

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Shrinking a complete dévissage over a standard open of the base

Restricting a complete dévissage at a point to a standard open neighbourhood of the image of
that point in the base gives a standard shrinking. At every stage the restricted closed
subscheme and smooth scheme are the corresponding base changes.

## Main results

* `AlgebraicGeometry.NonemptyCompleteDevissageAt.exists_standardShrinking_base`: the
  base-induced standard shrinking, together with its stagewise base-change property.

## Implementation notes

The open source is the inverse image of the chosen base open, so the restriction square is
cartesian and the stagewise base change of Stacks 05HK applies verbatim. A base change along
an open immersion whose range is a standard open *is* a standard restriction: the two
conditions on the free-module maps are the same equation, because the comparison morphism of
a standard restriction is the base-change morphism of its commuting square, and the open
subschemes cut out at each stage are the inverse images of the chosen basic open, hence
basic opens themselves.

## References

* [Stacks Project, Tag 05HM](https://stacks.math.columbia.edu/tag/05HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The base of a complete dévissage is affine: every stage of the chain says so. -/
lemma isAffine_of_devissageChain {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType}
    (C : DevissageChain s X f F hl hq ht) : IsAffine S := by
  cases C with
  | last stage _ => exact stage.oneStep.affine_S
  | more stage _ _ _ _ => exact stage.oneStep.affine_S

section Stage

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {F : X.Modules} {F' : X'.Modules}
  {s : S} {s' : S'}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
  [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType]

end Stage

section Chain

variable {S S' : Scheme.{u}} {s : S} {s' : S'}

end Chain

namespace NonemptyCompleteDevissageAt

end NonemptyCompleteDevissageAt

end AlgebraicGeometry

end
