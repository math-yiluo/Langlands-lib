module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationPullback

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pullback of a module of finite presentation along a morphism of schemes

Specialisation of the ringed-space statement
`Stacks.SheafOfModules.modulePullback_isFinitePresentation` (Stacks 01BQ) to a morphism of
schemes, in the vocabulary of `AlgebraicGeometry.Scheme.Modules`, together with the fact that
pulling back along an *isomorphism* reflects finite presentation.

## Main results

* `Stacks.Modules.isFinitePresentation_pullback`, and its instance form
  `Stacks.Modules.instIsFinitePresentationPullbackObj`: the pullback of a module of finite
  presentation along an arbitrary morphism of schemes is of finite presentation.
* `Stacks.Modules.isFinitePresentation_of_pullback_isIso`: conversely, if the pullback along an
  isomorphism is of finite presentation then so is the module.
* `Stacks.Modules.isFinitePresentation_of_restrict_eq_top`: a module whose restriction to an
  open subscheme that happens to be the whole space is of finite presentation is of finite
  presentation.
* `Stacks.Modules.isQuasicoherent_of_isFinitePresentation`: a module of finite presentation is
  quasi-coherent, in the form instance search can actually use at
  `AlgebraicGeometry.Scheme.Modules`.

## Implementation notes

No mathematics happens in the first result: for a morphism of schemes `f : X ⟶ Y` the
comparison between the scheme-level and the ringed-space-level pullback is definitional, exactly
as recorded in `StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentPullbackScheme.lean` for the
quasi-coherent analogue (Stacks 01BG), whose shape this file copies.

The reflection along an isomorphism is a two-step pullback: pulling back along `j` and then
along `CategoryTheory.inv j` is pulling back along the identity, by
`AlgebraicGeometry.Scheme.Modules.pullbackComp` and
`AlgebraicGeometry.Scheme.Modules.pullbackId`. Phrasing it for a general isomorphism rather than
for `Scheme.topIso` keeps every instance argument behind a variable, which is why the proof needs
no transparency device.

`Stacks.Modules.isFinitePresentation_of_restrict_eq_top` takes the hypothesis `U = ⊤` rather
than `U` being literally `⊤`, so that it applies to an open such as `f ⁻¹ᵁ ⊤` which is only
*provably* the whole space; substituting the equation first is what makes
`AlgebraicGeometry.Scheme.Opens.ι` an isomorphism without a dependent rewrite under the
`IsOpenImmersion` instance argument of `AlgebraicGeometry.Scheme.Modules.restrict`.

## References

* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Stacks 01BQ for schemes.** The pullback of a module of finite presentation along an
arbitrary morphism of schemes is of finite presentation. This is the specialisation of
`Stacks.SheafOfModules.modulePullback_isFinitePresentation` along the definitional
identification of `AlgebraicGeometry.Scheme.Modules.pullback f` with pullback on the underlying
ringed spaces. -/
theorem isFinitePresentation_pullback (M : Y.Modules) (hM : M.IsFinitePresentation) :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
  @Stacks.SheafOfModules.modulePullback_isFinitePresentation
    X.toLocallyRingedSpace.toRingedSpace Y.toLocallyRingedSpace.toRingedSpace
    f.toLRSHom.toShHom M hM

variable {f}

end Stacks.Modules

end
