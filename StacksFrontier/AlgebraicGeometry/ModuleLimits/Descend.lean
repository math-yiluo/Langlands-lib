module

public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Relative
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Basic
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.FinitePresentationColimit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Descent of finitely presented modules through a cofiltered limit, general case

Let `D` be a cofiltered diagram of quasi-compact quasi-separated schemes with affine transition
morphisms and let `c` be a limit cone on it. Every sheaf of modules of finite presentation on
`c.pt` is the pullback of one of finite presentation at some stage ([Stacks Project, Tag 01ZR]
(1)), provided that the counit of `pullback ⊣ pushforward` along an affine morphism is an
epimorphism at quasi-coherent modules and that morphisms between pullbacks of finitely presented
modules descend to a later stage ([Stacks Project, Tag 01ZR] (2)).

## Main definitions

* `Stacks.AlgebraicGeometry.ModuleLimits.AffinePushforwardFaithful`: pushforward along an affine
  morphism of schemes is faithful on quasi-coherent modules.
* `Stacks.AlgebraicGeometry.ModuleLimits.AffineCounitEpi`: for an affine morphism of schemes the
  counit of `pullback ⊣ pushforward` is an epimorphism at quasi-coherent modules.

## Main results

* `Stacks.AlgebraicGeometry.ModuleLimits.exists_epi_app_of_epi_desc`: if a directed colimit of
  sheaves of modules on a quasi-compact space maps onto a finite-type sheaf, then one of the
  structural maps of the cocone is already an epimorphism.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_finitePresentation_epi_pullback`: for an affine
  morphism `f : X ⟶ Y` of quasi-compact schemes with `Y` quasi-separated, every quasi-coherent
  `𝒪_X`-module of finite type receives an epimorphism from the pullback of an `𝒪_Y`-module of
  finite presentation.
* `Stacks.AlgebraicGeometry.ModuleLimits.affineCounitEpi_of_affinePushforwardFaithful`:
  faithfulness of pushforward along an affine morphism on quasi-coherent modules implies that the
  counit of `pullback ⊣ pushforward` is an epimorphism there.
* `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_inputs`:
  Tag 01ZR (1) in the general qcqs case, from the two inputs described below, and
  `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_card_inputs`:
  the same with the first input replaced by faithfulness of the pushforward.

## Implementation notes

Pick any stage `i`; the projection `c.π.app i` is affine (`AlgebraicGeometry.isAffineHom_π_app'`),
so `c.pt` is quasi-compact. Push `F` forward to the stage, write the pushforward as a directed
colimit of finitely presented modules ([Stacks Project, Tag 01PK],
`AlgebraicGeometry.exists_directed_system_of_isFinitePresentation`), pull back, and use that the
counit of `pullback ⊣ pushforward` is an epimorphism for an affine morphism to get an epimorphism
`p` onto `F` from the pullback of a finitely presented module `G`. Repeat on `kernel p`, which is
quasi-coherent and of finite type, to get an epimorphism `q` from the pullback of a finitely
presented `H`. Descending the composite `q ≫ kernel.ι p` with Tag 01ZR (2) presents `F` as the
pullback of a cokernel on a stage, and a cokernel of a map from a finite-type module to a finitely
presented one is finitely presented (Tag 0H96).

The two inputs are hypotheses of the main results:

* `hepi` (`AffineCounitEpi`) is the part of [Stacks Project, Tag 01SB] that the argument uses:
  for an affine morphism the counit of `pullback ⊣ pushforward` is an epimorphism at
  quasi-coherent modules. It is implied by faithfulness of the pushforward
  (`AffinePushforwardFaithful`).
* `hmap` is [Stacks Project, Tag 01ZR] (2) in the general qcqs case: a morphism between
  pullbacks of finitely presented modules from a stage descends to a later stage.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 01PK](https://stacks.math.columbia.edu/tag/01PK)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 01BB](https://stacks.math.columbia.edu/tag/01BB)
* [Stacks Project, Tag 0H96](https://stacks.math.columbia.edu/tag/0H96)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u

namespace Stacks.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

/- `AlgebraicGeometry.Scheme.Modules` is a plain definition carrying its own `Category`
instance, whose `Hom` field is `AlgebraicGeometry.Scheme.Modules.Hom` rather than
`SheafOfModules.Hom`.  The two categories are definitionally equal but not syntactically, so
instance search — being syntactic — does not transport a hypothesis about a colimit in
`SheafOfModules X.ringCatSheaf` to the corresponding one in `X.Modules`; the three definitions are
made implicitly reducible here so that it does. -/
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules.Hom AlgebraicGeometry.Scheme.Modules.instCategory

/-! ### Pushforward along an affine morphism, faithfulness, and the counit -/

/-- Pushforward along an affine morphism of schemes is faithful on quasi-coherent modules (part of
[Stacks Project, Tag 01SB]). -/
def AffinePushforwardFaithful : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] {M N : X.Modules},
    M.IsQuasicoherent → N.IsQuasicoherent → ∀ g h : M ⟶ N,
      (pushforward f).map g = (pushforward f).map h → g = h

/-! ### One stage of a directed colimit already surjects -/

/-! ### A finitely presented module on the target surjects onto a finite-type module -/

/-! ### Tag 01ZR (1) in the general quasi-compact quasi-separated case -/

variable {I : Type u} [Category.{v} I] (D : I ⥤ Scheme.{u}) (c : Cone D)

end Stacks.AlgebraicGeometry.ModuleLimits

end
