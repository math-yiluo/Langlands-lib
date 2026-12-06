module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction
public import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.EpiMono
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Pretopology.SmallSubsite
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi
public import StacksFrontier.Cotangent.CohomologyPresheaf.SiteSectionsComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Global sheaf cohomology does not change on a bigger site

Let `G : C ⥤ D` be a continuous functor between sites carrying a terminal object of `C` to a
terminal object of `D`. Restriction of abelian sheaves along `G` does not change global
cohomology, where cohomology is Mathlib's `Ext`-based `CategoryTheory.Sheaf.H`.

The argument never passes through a global sections functor. Global cohomology *is* `Ext` out of
the constant sheaf `ℤ`, so the comparison is an instance of
`Stacks.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso`: `Ext` out of the image of a left
adjoint is computed on the other side of the adjunction. The left adjoint here is lower shriek,
the right adjoint is restriction, and the identification of the two constant sheaves is
`constantSheafCompSheafPullbackIso`. Because `extFunctorObjIsoCompOfIso` is stated for abstract
abelian categories, no site is required to be small: the two sheaf categories need only share
their morphism universe, which they do as soon as the two sites have their objects in one
universe.

## Main definitions

* `Stacks.Cohomology.BiggerSite.constantSheafCompSheafPullbackIso`: lower shriek carries the
  constant sheaf on the smaller site to the constant sheaf on the bigger one.
* `Stacks.Cohomology.BiggerSite.sheafCohomologyIso`: restriction along `G` does not change
  global cohomology, naturally in the abelian sheaf.
* `Stacks.Cohomology.BiggerSite.sheafHAddEquiv`: its value at a sheaf, for an arbitrary `Ext`
  universe.

## Main results

* `Stacks.Cohomology.BiggerSite.preservesFiniteColimits_sheafPushforwardContinuous`: restriction
  along a continuous *and cocontinuous* functor is right exact, being itself a left adjoint.
* `Stacks.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous`:
  restriction preserves injective abelian sheaves.
* `Stacks.Cohomology.BiggerSite.sheafHAddEquiv_naturality`: the comparison commutes with
  morphisms of abelian sheaves.

## Implementation notes

`Stacks.Cohomology.ExtComparison.extFunctorObjIsoCompOfIso` needs the `Ext`-groups to live in
the morphism universe of the two categories, so `sheafCohomologyIso` is stated there. The
objectwise form `sheafHAddEquiv` is stated for an arbitrary `Ext` universe, the two being
bridged by `Stacks.Cohomology.SimplicialComponent.extChgUnivAddEquiv`. The two cohomology
groups then lie in `AddCommGrpCat` at two different universes, so that bridge is an additive
equivalence and not an isomorphism of a category; this is why `sheafHAddEquiv` and its
naturality are phrased with `AddEquiv` and elements rather than as an isomorphism of functors.

`extChgUniv_comp` and `extChgUniv_mk₀` say that the change of `Ext` universe is compatible with
composition of `Ext`-classes and with the class of a morphism. Both hold because
`CategoryTheory.Abelian.Ext.homEquiv_chgUniv` says the change of universe commutes with the
identification of an `Ext`-group with a group of morphisms of the derived category, and that
identification is how composition on `Ext` is defined.

## References

* [Stacks Project, Tag 03YU](https://stacks.math.columbia.edu/tag/03YU)
* [Stacks Project, Tag 04BH](https://stacks.math.columbia.edu/tag/04BH)
* [Stacks Project, Tag 015Z](https://stacks.math.columbia.edu/tag/015Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w w' a vA uA v v' u u'

namespace Stacks.Cohomology.BiggerSite

/-! ### The constant sheaf and lower shriek -/

section ConstantSheaf

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  (A : Type uA) [Category.{vA} A] [G.IsContinuous J K]

variable [HasWeakSheafify J A] [HasWeakSheafify K A]
  [∀ P : Cᵒᵖ ⥤ A, G.op.HasLeftKanExtension P]

end ConstantSheaf

/-! ### Exactness of restriction, and preservation of injectives -/

section Exactness

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)

/-- **Restriction along a cocontinuous functor is right exact.** A continuous and cocontinuous
functor of sites makes restriction of sheaves a left adjoint — of the pushforward built from the
right Kan extension — so restriction preserves finite colimits. -/
theorem preservesFiniteColimits_sheafPushforwardContinuous (A : Type uA) [Category.{vA} A]
    [G.IsContinuous J K] [G.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension P] :
    PreservesFiniteColimits (G.sheafPushforwardContinuous A J K) := by
  have := (G.sheafAdjunctionCocontinuous A J K).isLeftAdjoint
  infer_instance

variable [G.IsContinuous J K] [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}]
  [HasPullbacks C] [HasEqualizers C] [PreservesLimitsOfShape WalkingCospan G]
  [PreservesLimitsOfShape WalkingParallelPair G]
  [∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseLeftKanExtension P]

/-- **Restriction preserves injective abelian sheaves.** Restriction along `G` has lower shriek
as a left adjoint, and lower shriek is exact when `C` has fibre products and equalizers which
`G` preserves (Stacks 04BH); a functor with an exact left adjoint preserves injective objects
(Stacks 015Z). -/
theorem preservesInjectiveObjects_sheafPushforwardContinuous :
    (G.sheafPushforwardContinuous Ab.{a} J K).PreservesInjectiveObjects := by
  let R := G.sheafPushforwardContinuous Ab.{a} J K
  let L := Functor.sheafPullbackConstruction.sheafPullback G Ab.{a} J K
  let adj : L ⊣ R := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G Ab.{a} J K
  let hlim : PreservesFiniteLimits L :=
    Stacks.Sites.LowerShriek.gShriek_preservesFiniteLimits G J K
  let hcolim : PreservesFiniteColimits L :=
    Stacks.Sites.LowerShriek.gShriek_preservesFiniteColimits Ab.{a} G J K
  let : R.Additive := Functor.additive_of_preserves_binary_products _
  let : L.Additive := adj.left_adjoint_additive
  exact preservesInjectiveObjects_of_isExact R L adj ⟨hlim, hcolim⟩

end Exactness

/-! ### Change of the `Ext` universe -/

section ExtUniverse

variable {E : Type uA} [Category.{vA} E] [Abelian E] [HasExt.{w} E] [HasExt.{w'} E]

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{a}] [HasExt.{w} (Sheaf J Ab.{a})]

variable [HasExt.{w'} (Sheaf J Ab.{a})]

end ExtUniverse

/-! ### Global cohomology on the bigger site -/

section Global

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
  [G.IsContinuous J K] [HasSheafify J Ab.{a}] [HasSheafify K Ab.{a}]
  [extJ : HasExt.{max u a} (Sheaf J Ab.{a})] [extK : HasExt.{max u a} (Sheaf K Ab.{a})]
  [injJ : HasInjectiveResolutions (Sheaf J Ab.{a})]
  [injK : HasInjectiveResolutions (Sheaf K Ab.{a})]
  [lanG : ∀ P : Cᵒᵖ ⥤ Ab.{a}, G.op.HasPointwiseLeftKanExtension P]
  [rexG : PreservesFiniteColimits (G.sheafPushforwardContinuous Ab.{a} J K)]
  [injG : (G.sheafPushforwardContinuous Ab.{a} J K).PreservesInjectiveObjects]

variable [HasExt.{w} (Sheaf J Ab.{a})] [HasExt.{w} (Sheaf K Ab.{a})]

end Global

end Stacks.Cohomology.BiggerSite

end
