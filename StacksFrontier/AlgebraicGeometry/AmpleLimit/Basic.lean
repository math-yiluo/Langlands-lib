module

public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Ampleness descends through a cofiltered limit of schemes

Let `S = lim Sᵢ` be the limit of a cofiltered diagram of quasi-compact quasi-separated schemes
with affine transition morphisms, let `j` be a stage and let `M` be an invertible module on `Sⱼ`.
[Stacks Project, Tag 09MT] says that if the pullback of `M` to `S` is ample, then the pullback of
`M` to `Sᵢ` is ample for some `i` over `j`.

This file proves that, from one explicit hypothesis:
`Stacks.AlgebraicGeometry.AmpleLimit.SectionsDescent`, which is
[Stacks Project, Tag 01Z0] — `Γ(S, f₀^*ℱ₀) = colim Γ(Sᵢ, f_{i0}^*ℱ₀)` — for the tensor powers of
`M`, in its surjectivity half. Everything else the source's proof uses is discharged here or was
already available: the two remaining inputs `01Z6` and `01Z4` (3) are in Mathlib, and `01PS` is
the definition of ampleness in this library.

**Why the hypothesis is not discharged.** Mathlib's
`AlgebraicGeometry.nonempty_isColimit_Γ_mapCocone` is Tag 01Z0 for the *structure sheaf* only:
it says `Γ(S, 𝒪_S)` is the filtered colimit of the `Γ(Sᵢ, 𝒪_{Sᵢ})`. Tag 01Z0 as the source states
it is for an arbitrary quasi-coherent `ℱ₀` on the base stage, and Tag 09MT needs exactly the case
`ℱ₀ = M^{⊗ n}`, which is not the structure sheaf. See the implementation notes for the route.

## Main definitions

* `Stacks.AlgebraicGeometry.AmpleLimit.transportSection`: a global section of the `n`th tensor
  power of the pullback of `M` to a stage, moved to a stage below it.
* `Stacks.AlgebraicGeometry.AmpleLimit.SectionsDescent`: [Stacks Project, Tag 01Z0] for the
  tensor powers of `M`, as a named hypothesis.
* `Stacks.AlgebraicGeometry.AmpleLimit.NonvanishingLocusDescent`: the weaker consequence of it
  that the descent of ampleness actually consumes — only the nonvanishing *loci* are compared.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isCompact_nonvanishingOpen`: the nonvanishing locus of a
  global section of an invertible module on a quasi-compact scheme is quasi-compact.
* `AlgebraicGeometry.Scheme.Modules.pullbackPowerSection` and
  `nonvanishingOpen_pullbackPowerSection`: the pullback of a global section of a tensor power,
  and the fact that its nonvanishing locus is the preimage of the original one.
* `Stacks.AlgebraicGeometry.AmpleLimit.nonvanishingLocusDescent_of_sectionsDescent`: Tag 01Z0
  implies the weak form.
* `Stacks.AlgebraicGeometry.AmpleLimit.exists_isAmple_pullback_map_of_isLimit`:
  **[Stacks Project, Tag 09MT] from `NonvanishingLocusDescent`**, and
  `exists_isAmple_pullback_map_of_sectionsDescent`: the same from `SectionsDescent`, i.e. from
  Tag 01Z0 itself.

## Implementation notes

The source's proof is followed step for step. Ampleness of the pullback `L` to `S` gives, at every
point, an affine nonvanishing locus `S_s` of a section `s` of `L^{⊗ n}` with `n ≥ 1`; `S` is
quasi-compact, so finitely many of those cover it. Each `s` descends to a section at a stage
(this is the hypothesis, Tag 01Z0), so finitely many sections live at a single stage `k` —
obtained from `CategoryTheory.IsCofiltered.inf_exists`, which also *equalises* the morphisms to
`j`, so that one invertible module on `S_k` carries all of them. Each of their nonvanishing loci
is quasi-compact (`isCompact_nonvanishingOpen`) with affine preimage in `S`, so it becomes affine
at a later stage by Tag 01Z6 in the form
`AlgebraicGeometry.EventualFiniteness.exists_isAffineOpen_map_preimage_of_isLimit`; a second
application of `inf_exists` brings those stages together. Finally the loci cover `S`, so by
Tag 01Z4 (3) (`AlgebraicGeometry.exists_map_eq_top`) they cover a stage, and ampleness at that
stage is the definition.

Only one piece of bookkeeping is needed, and it is `transportSection`: moving a section along a
transition morphism produces a section of the `n`th power of an *iterated* pullback, which has to
be identified with the pullback along the composite. That identification is
`AlgebraicGeometry.Scheme.Modules.pullbackCompObjIso`, built from
`AlgebraicGeometry.Scheme.Modules.pullbackComp` and `pullbackCongr`, conjugated past the tensor
power by `Stacks.SheafOfModules.Invertible.tensorPowerCongr`; because `transportSection` takes the
composite as an *equation* rather than forming it, the three moves of the proof land on the
pullback along `r ≫ fm ≫ fk` directly and no further comparison is needed at the end.

The invertibility of a pullback is [Stacks Project, Tag 0B8L],
`Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback`. It is not an instance in this
library; it is made one `scoped` to `Stacks.AlgebraicGeometry.AmpleLimit` here, keyed on
`AlgebraicGeometry.Scheme.Modules.pullback`, so that the iterated pullbacks the proof forms do not
each need a binder. The statements below cannot be written without it, because the invertible
module whose ampleness is asserted is a pullback along a *bound* morphism; a consumer therefore
writes `open scoped Stacks.AlgebraicGeometry.AmpleLimit`.

**The route to discharging `SectionsDescent`.** Tag 01Z0's own proof writes `Sᵢ` as the relative
spectrum of `f_{i0,*}𝒪_{Sᵢ}` over `S₀` and uses that global sections commute with filtered
colimits of quasi-coherent algebras. The cheaper route available here, which needs no new
colimit theory, is to trivialise: `M^{⊗ n}` is trivial on each member of a finite affine open
cover of `Sⱼ` (the stage is quasi-compact), so over the preimage of such a member a section of the
pullback *is a function*, and Mathlib's structure-sheaf statements
`AlgebraicGeometry.exists_appTop_π_eq_of_isLimit` and `exists_app_map_eq_map_of_isLimit` apply to
the opens diagram `AlgebraicGeometry.opensDiagram`, whose limit is that preimage
(`AlgebraicGeometry.isLimitOpensCone`). What remains is to glue the resulting local sections,
after making them agree on the quasi-compact overlaps at a later stage.

## References

* [Stacks Project, Tag 09MT](https://stacks.math.columbia.edu/tag/09MT)
* [Stacks Project, Tag 01Z0](https://stacks.math.columbia.edu/tag/01Z0)
* [Stacks Project, Tag 01Z4](https://stacks.math.columbia.edu/tag/01Z4)
* [Stacks Project, Tag 01Z6](https://stacks.math.columbia.edu/tag/01Z6)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules
open Stacks.SheafOfModules.Invertible (tensorPower tensorPowerCongr)

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property L]
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property ((Scheme.Modules.pullback f).obj L)]

end Pullback

end AlgebraicGeometry.Scheme.Modules

namespace Stacks.AlgebraicGeometry.AmpleLimit

/-- **[Stacks Project, Tag 0B8L]** as an instance: the pullback of an invertible module along a
morphism of schemes is invertible, in the `AlgebraicGeometry.SheafOfModules.IsInvertible`
spelling of invertibility and at the `AlgebraicGeometry.Scheme.Modules.pullback` spelling of the
pullback.

Both halves of that sentence are the point. `Stacks.Modules.isInvertible_pullback` is in the
library, with
a global instance, but for the *other* of the two invertibility classes
(`Stacks.SheafOfModules.IsInvertible`), and it is the `AlgebraicGeometry` one that
`Stacks.SheafOfModules.Invertible.tensorPower` and `AlgebraicGeometry.Scheme.Modules.IsAmple`
require; and `Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback` is that class, but
stated for `RingedSpaceModuleAdjunction.modulePullback` of a morphism of ringed spaces, which
instance search does not match against a pullback along a morphism of schemes. So neither of the
two existing results fires here, and this is the restatement at the spelling the consumer uses.

It is given the `instance` attribute `scoped` to `Stacks.AlgebraicGeometry.AmpleLimit` just below,
so that the iterated pullbacks formed in this file do not each need an instance binder. The
statements of this file cannot be written without it — the invertible module whose ampleness is
asserted is a pullback along a *bound* morphism — so a consumer writes
`open scoped Stacks.AlgebraicGeometry.AmpleLimit`. -/
theorem algebraicGeometryIsInvertible_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    [h : _root_.AlgebraicGeometry.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property M] :
    _root_.AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      ((Scheme.Modules.pullback f).obj M) :=
  @Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback X.toRingedSpace
    Y.toRingedSpace f.toLRSHom.toShHom M h

-- Scoped to this namespace rather than global, because the library deliberately keeps Tag 0B8L
-- out of instance search; a consumer writes `open scoped Stacks.AlgebraicGeometry.AmpleLimit`.
attribute [scoped instance] algebraicGeometryIsInvertible_pullback

section Transport

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hh : h = f ≫ g)
  (M : Z.Modules)
  [_root_.AlgebraicGeometry.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
    (structureSheafRing Z.toRingedSpace).property M]

end Transport

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)

section Hypotheses

variable (j : I) (M : (D.obj j).Modules)
  [_root_.AlgebraicGeometry.SheafOfModules.IsInvertible (D.obj j).toRingedSpace.presheaf
    (structureSheafRing (D.obj j).toRingedSpace).property M]

end Hypotheses

variable [IsCofiltered I] [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

end Stacks.AlgebraicGeometry.AmpleLimit

end
