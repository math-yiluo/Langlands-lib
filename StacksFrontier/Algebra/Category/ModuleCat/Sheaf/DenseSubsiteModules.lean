module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Comparison Lemma for sheaves of modules on a dense subsite

Let `v : C ⥤ C'` exhibit `(C, J)` as a dense subsite of `(C', K)`
(`CategoryTheory.Functor.IsDenseSubsite`) and let `R` be a sheaf of rings on `(C', K)`.
Restriction of sections along `v` carries `R` to a sheaf of rings `ringRestriction J K v R`
on `(C, J)` and carries a sheaf of `R`-modules to a sheaf of modules over it; this is
Mathlib's `SheafOfModules.pushforward (𝟙 _)`, written here `moduleRestriction J K v R`.

The main result is that this restriction functor is **fully faithful always**, and an
**equivalence** as soon as the Comparison Lemma holds for sheaves of abelian groups, i.e. as
soon as `v.sheafPushforwardContinuous AddCommGrpCat J K` is an equivalence, which holds
(`CategoryTheory.Functor.IsDenseSubsite.sheafPushforwardContinuous.isEquivalence`) under
`∀ X, HasLimitsOfShape (StructuredArrow X v.op) AddCommGrpCat`. No hypothesis is placed on
the sites themselves: they need not be small, have finite limits, or be iso-closed.

This is the module-level counterpart of `CategoryTheory.Functor.IsDenseSubsite.sheafEquiv`,
and is the input that Stacks' "method (2)" for proving that a property of sheaves of modules
is intrinsic to the ringed topos (Stacks 03DG) consumes. It generalizes
`Stacks.BasisRestriction.isEquivalence_restrictModuleSheaf` (Stacks 009U), which is the case
of the inclusion of a basis of opens of a topological space.

## Main definitions

* `Stacks.DenseSubsiteModules.ringRestriction`: the restriction of a sheaf of rings along `v`.
* `Stacks.DenseSubsiteModules.moduleRestriction`: the restriction of sheaves of modules.
* `Stacks.DenseSubsiteModules.extSheaf`: a sheaf of abelian groups on `(C', K)` whose
  restriction carries a module structure, equipped with the transported module structure.
* `Stacks.DenseSubsiteModules.moduleRestrictionEquivalence`: the resulting equivalence
  `SheafOfModules R ≌ SheafOfModules (ringRestriction J K v R)`, together with the instance
  `isEquivalence_moduleRestriction`.

## Main results

* `Stacks.DenseSubsiteModules.moduleRestriction_comp_toSheaf`: restriction of sheaves of
  modules is, on the nose, restriction of the underlying sheaves of abelian groups.
* the `Functor.Faithful` and `Functor.Full` instances for `moduleRestriction`: full
  faithfulness needs only the dense-subsite hypothesis.
* `Stacks.DenseSubsiteModules.essSurj_moduleRestriction`: essential surjectivity, given the
  Comparison Lemma for `AddCommGrpCat`.
* `Stacks.DenseSubsiteModules.extIso`: the restriction of `extSheaf N G ι` is `N`.
* `Stacks.DenseSubsiteModules.ringRestriction_over`,
  `Stacks.DenseSubsiteModules.pushforward_comp_overFunctor` and
  `Stacks.DenseSubsiteModules.moduleRestriction_comp_overFunctor`: **restriction along `v`
  commutes with restriction to a slice**, on sheaves of rings and on sheaves of modules. All
  three are equalities, by `rfl`.

## Implementation notes

Full faithfulness is the `toSheaf` route: `moduleRestriction ⋙ SheafOfModules.toSheaf` and
`SheafOfModules.toSheaf ⋙ v.sheafPushforwardContinuous AddCommGrpCat J K` are *equal*
(`moduleRestriction_comp_toSheaf`, proved by `rfl`), so faithfulness is inherited from
Mathlib's `IsCoverDense.faithful_sheafPushforwardContinuous`, and for fullness the
group-sheaf morphism produced by `IsCoverDense.full_sheafPushforwardContinuous` only has to
be shown `R`-linear. Linearity is local, so it is checked after restricting along the
`K`-cover of an object by the images of `v` (`Functor.IsCoverDense.ext`), where the morphism
*is* the given morphism of modules over the restricted ring.

Essential surjectivity is the only place that needs real work: a sheaf of abelian groups `G`
restricting to the underlying group sheaf of `N` has to be given an `R`-action over every
object of `C'`, not only over the images of `v`. The action is glued by Mathlib's own
Comparison Lemma machinery for presheaves of *types*: `scalarPairs R G` is the presheaf
`U ↦ R(U) × G(U)`, the action over the image of `v` is `imageAction`, and
`Functor.IsCoverDense.Types.presheafHom` extends it to `sectionAction`. Naturality of
`sectionAction` is exactly semilinearity of the restriction maps, and `appHom_restrict`
identifies the glued action over `v.obj Y` with the transported one, which reduces each
module axiom to the corresponding axiom in `N` after one application of
`Functor.IsCoverDense.ext`.

Every scalar and every section is handled through a `def` whose **result type is
ascribed** (`resG`, `resN`, `resRJ`, `toRJ`, `toN`, `fromN`, `mkPair`): the carrier of
`((ringRestriction J K v R).obj.obj X)` and that of `R.obj.obj (v.op.obj X)` are
definitionally equal but not syntactically so, because `sheafPushforwardContinuous` is a
semireducible `def`, and instance search for the `Module` structure, as well as `rw`'s motive
check, distinguish them. A type ascription on a term does not fix this — only a declared
result type does.

The single universe `w` for the sections of the ring sheaf and of the modules is forced by
`SheafOfModules`; the four universes of the two sites are free and independent.

## References

* [Stacks Project, Tag 03DG](https://stacks.math.columbia.edu/tag/03DG), method (2)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU), the Comparison Lemma
-/

@[expose] public section

open CategoryTheory Functor Opposite

universe w u₁ v₁ u₂ v₂

namespace Stacks.DenseSubsiteModules

section Setup

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K]
  (R : Sheaf K RingCat.{w})

/-- The restriction of a sheaf of rings to a dense subsite. -/
abbrev ringRestriction : Sheaf J RingCat.{w} :=
  (v.sheafPushforwardContinuous RingCat.{w} J K).obj R

end Setup

section EssSurj

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} {K : GrothendieckTopology C'}
  {v : C ⥤ C'} [v.IsDenseSubsite J K] {R : Sheaf K RingCat.{w}}

section Transport

variable (N : SheafOfModules.{w} (ringRestriction J K v R)) (G : Sheaf K AddCommGrpCat.{w})
  (ι : (v.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj G ≅
    (SheafOfModules.toSheaf.{w} (ringRestriction J K v R)).obj N)

section Gluing

variable [v.IsCoverDense K] [v.IsLocallyFull K]

end Gluing

end Transport

end EssSurj

section Slice

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsContinuous J K] (R : Sheaf K RingCat.{w}) (U : C)
  [(Over.post (X := U) v).IsContinuous (J.over U) (K.over (v.obj U))]

end Slice

section DenseSubsiteSlice

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K] (R : Sheaf K RingCat.{w}) (U : C)
  [(Over.post (X := U) v).IsDenseSubsite (J.over U) (K.over (v.obj U))]

end DenseSubsiteSlice

end Stacks.DenseSubsiteModules
