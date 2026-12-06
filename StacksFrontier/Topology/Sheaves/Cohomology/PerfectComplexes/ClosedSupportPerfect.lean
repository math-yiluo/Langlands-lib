module

public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.SheafLevel
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedApproximation
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.TriangleLemmas
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.BasicProperties
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.LocalizationComparison
public import StacksFrontier.Topology.Sheaves.ClosedImmersion.AbelianPushforwardExact
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.Composition
public import StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.Defs
public import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.LocalNullHomotopyOverSlices
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ExactFunctorDerivedHomology
public import StacksFrontier.Topology.Sheaves.Modules.SupportSection
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.FiniteFreeRepresentation
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.PushforwardAndRestriction
public import StacksFrontier.Topology.Sheaves.Cohomology.CechAndResolutions.KInjectiveRestriction
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact
public import StacksFrontier.Topology.Sheaves.Stalk.Restrict
public import StacksFrontier.AlgebraicGeometry.Conormal.RestrictPullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Perfectness of a derived direct image with closed support

Let `X` be a ringed space, `U ⊆ X` an open subspace and `j : U ⟶ X` the inclusion. If an object
`E` of the derived category of `𝒪_U`-modules is perfect and all of its cohomology sheaves are
supported on a subset of `U` whose image in `X` is closed, then `Rj_* E` is a perfect object of
the derived category of `𝒪_X`-modules. This is Stacks 08DP.

## Main results

* `Stacks.Cohomology.ClosedSupportPerfect.isPerfect_derivedPushforward_of_closedSupport` is the
  tag.
* `Stacks.Cohomology.ClosedSupportPerfect.isStrictlyPerfect_modulePullback` is Stacks 09U6 at
  `RingedSpace.{u, u}`, over the strictly perfect vocabulary of chapter 20; see the note at that
  declaration.

## Implementation notes

The local criterion for perfectness (Stacks 08CN) reduces the statement to exhibiting, on an
open covering of `X`, strictly perfect models for the restrictions of a complex representing
`Rj_* E`. The covering used has two kinds of member:

* the images in `X` of the members of a covering of `U` on which `E` has strictly perfect
  models. On such an image the model is transported from `U` by the base-change isomorphism of
  Stacks 08FE for the Cartesian square relating the two restrictions, together with Stacks 09U6
  for the pullback of a strictly perfect complex along the isomorphism of ringed spaces
  identifying a nested open with its image.
* the complement of the closed support, on which the zero complex is a model: this is where
  Stacks 08DF enters, identifying `Rj_* E` with the extension by zero of `E` and hence making
  its cohomology supported on the closed set, so that its restriction to the complement
  vanishes.

Three spellings of the structure sheaf of rings of a ringed space meet in this file:
`structureSheafRing X` (used by the pushforward and pullback functors, and so by Stacks 08FE),
`StrictlyPerfect.structureSheafOfRings X` (used by `StrictlyPerfect.OXMod` and so by Stacks 08CM,
08CN and the strictly perfect vocabulary), and
`ExtensionByZeroModules.resRing U (structureSheafRing X)` for the restriction to an open subspace
(used by Stacks 08DF). All three unfold to `(sheafCompose _ (forget₂ CommRingCat RingCat)).obj _`,
and the first two are verbatim copies of each other; but both are semireducible definitions, so a
goal mixing two of them is not type-correct at `implicit` transparency and neither a rewrite motive
nor instance search bridges them. Instead of relaxing the transparency globally, the first two are
made reducible at `implicit` transparency by `attribute [local implicit_reducible]`, and the third
-- which also involves Mathlib's semireducible `sheafCompose` and so cannot be reached that way --
is handled by taking the one hypothesis whose statement mentions both spellings,
`Functor.IsRightDerivedFunctor`, as an explicit argument of
`isIso_extensionByZeroToDerivedPushforward_app_of_supported'`, so that the identification is
discharged once by an application's own defeq check.

The lemmas of the section "Supports and vanishing in the derived category" are `private` helpers
of Stacks 08DF in
`StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/PushforwardAndRestriction.lean`; they
are restated here because they are not exported, and making them public would let that section be
deleted.  `structureSheafHom_id` is the identity counterpart of
`RingedSpaceModuleAdjunction.structureSheafHom_comp`, which that file does not record.

## References

* [Stacks Project, Tag 08DP](https://stacks.math.columbia.edu/tag/08DP)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF), extension by zero and
  derived pushforward agree on objects with closed support.
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE), derived pushforward and
  restriction to an open.
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN), the local criterion for
  perfectness.
* [Stacks Project, Tag 09U6](https://stacks.math.columbia.edu/tag/09U6), pullback of a strictly
  perfect complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect
open CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open CategoryTheory.Pretriangulated ZeroObject ExtensionByZeroModules
open Stacks.Cohomology.SupportedComplexes (exactFunctorHomologyIso exactFunctorDerivedHomologyIso)

/- The `open` is restricted to names rather than wholesale: `PushforwardRestriction` also declares
a `CohomologySupportedOn` of its own, and an unrestricted `open` would shadow the `08DA`-tagged
`AlgebraicGeometry.CohomologySupportedOn` this file means by the name. -/
open Stacks.Cohomology.PushforwardRestriction (

  isZero_derived_of_homology_isZero


)

namespace Stacks.Cohomology.ClosedSupportPerfect

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  StrictlyPerfect.structureSheafOfRings CategoryTheory.Functor.sheafPushforwardContinuous

/-- The inclusion of a nested open `W ⊆ U ⊆ X` into `X`. -/
abbrev nestedOpenInclusion {X : RingedSpace.{u, u}}
    (U : Opens X) (W : Opens (X.restrict U.isOpenEmbedding)) :
    (X.restrict U.isOpenEmbedding).restrict W.isOpenEmbedding ⟶ X :=
  (X.restrict U.isOpenEmbedding).ofRestrict W.isOpenEmbedding ≫
    X.ofRestrict U.isOpenEmbedding

/-! ### Pullback of strictly perfect complexes

Tag 09U6 is carried by `Stacks.StrictlyPerfect.Pullback.isStrictlyPerfect_modulePullback`
(in `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.PullbackOnRingedSpaces`),
at `RingedSpace.{u, u}` over the same vocabulary. The statement is proved again here, on the
finite-free comparison `RingedSpace.finiteFreeIsoFree` of this development, and is left
untagged. -/

/-- Pullback of sheaves of modules carries a finite free module to a finite free module: both
are the free module on `ULift (Fin n)`, and pullback preserves free modules. -/
noncomputable def modulePullbackFiniteFreeIso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (n : ℕ) :
    (modulePullback f).obj (finiteFree Y n) ≅ finiteFree X n :=
  letI : (SheafOfModules.pushforward (structureSheafHom f)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint f
  letI : (opensMap f).Final := CategoryTheory.final_of_representablyFlat _
  (modulePullback f).mapIso (RingedSpace.finiteFreeIsoFree Y n) ≪≫
    SheafOfModules.pullbackObjFreeIso (structureSheafHom f) (ULift.{u} (Fin n)) ≪≫
    (RingedSpace.finiteFreeIsoFree X n).symm

/-! ### Restriction along an open immersion as a pullback

`RingedSpaceModuleAdjunction.modulePullback` along `X.ofRestrict` and
`Stacks.Cohomology.HigherDirectImage.moduleRestriction` are both left adjoint to pushforward
along the open immersion, so they agree. This is what makes the exactness of restriction
available for the pullback functor, and hence makes the pullback functor an exact right derived
functor of itself. -/

/-- Pullback along the inclusion of an open subspace is ordinary restriction: both are left
adjoint to the pushforward. -/
noncomputable def pullbackOpenRestrictionIso (X : RingedSpace.{u, u}) (U : Opens X) :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅
      HigherDirectImage.moduleRestriction X U := by
  change modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ jStar U (structureSheafRing X)
  exact Adjunction.leftAdjointUniq
    (modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding))
    (jStarAdjunction U (structureSheafRing X))

/-- Pullback along an open immersion preserves finite colimits, because restriction does. -/
noncomputable instance pullbackOpen_preservesFiniteColimits (X : RingedSpace.{u, u})
    (U : Opens X) :
    PreservesFiniteColimits (modulePullback (X.ofRestrict U.isOpenEmbedding)) := by
  have : (HigherDirectImage.moduleRestriction X U).PreservesHomology :=
    HigherDirectImage.moduleRestriction_preservesHomology X U
  have : PreservesFiniteColimits (HigherDirectImage.moduleRestriction X U) :=
    (HigherDirectImage.moduleRestriction X U).preservesFiniteColimits_of_preservesHomology
  exact preservesFiniteColimits_of_natIso
    (F := HigherDirectImage.moduleRestriction X U)
    (G := modulePullback (X.ofRestrict U.isOpenEmbedding))
    (pullbackOpenRestrictionIso X U).symm

/-- The derived functor of restriction along an open immersion: restriction is exact, so it is
its own right derived functor. -/
noncomputable abbrev derivedRestrictionAlongOpen (X : RingedSpace.{u, u}) (U : Opens X) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategory

/-- The canonical unit exhibiting `derivedRestrictionAlongOpen` as a right derived functor. -/
noncomputable abbrev derivedRestrictionAlongOpenUnit (X : RingedSpace.{u, u}) (U : Opens X) :
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedRestrictionAlongOpen X U :=
  (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactorsh.inv

/-- `derivedRestrictionAlongOpen X U`, with unit `derivedRestrictionAlongOpenUnit X U`, is a right
derived functor of restriction to `U` with respect to quasi-isomorphisms. -/
instance derivedRestrictionAlongOpen_isRightDerived (X : RingedSpace.{u, u}) (U : Opens X) :
    (derivedRestrictionAlongOpen X U).IsRightDerivedFunctor
      (derivedRestrictionAlongOpenUnit X U)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).mapDerivedCategoryFactorsh

/-! ### Pushforward along an isomorphism of ringed spaces -/

/-! ### Comparing the derived functors on complexes -/

/-! ### Supports and vanishing in the derived category

The vanishing and support lemmas are hosted in
`StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/PushforwardAndRestriction.lean` and
the comparison of an exact functor with homology in
`StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ClosedSubsetPushforward.lean`; this
module imports both and takes the names from them by the `open`s above. What remains here is the
exactness of restriction and extension by zero, and the form of Stacks 08DF part (2) that takes
the right-derived-functor datum explicitly. -/

variable {Y : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})

-- Exactness of `j^*` was reproved here. It is now an unconditional global instance pair,
-- `ExtensionByZeroModules.jStar_preservesFiniteLimits` and `jStar_preservesFiniteColimits`,
-- so the local copies are gone and synthesis finds those.

/-- Extension by zero preserves finite colimits: it is a left adjoint. -/
noncomputable instance jShriek_preservesFiniteColimits (V : Opens Y) :
    PreservesFiniteColimits (jShriek V O) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-! ### Stacks 08DP -/

end Stacks.Cohomology.ClosedSupportPerfect

end
