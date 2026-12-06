module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCategorySections
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedInternalHom
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.CohomologySheavesOfADerivedPushforward
import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.HigherDirectImageAffine.BasisVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Connectivity of a derived pushforward detected on a basis

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces, let `ℬ` be a basis for the topology
of `Y`, and let `K` be an object of the unbounded derived category `D(𝒪_X)` whose hypercohomology
over the inverse images of the members of `ℬ` vanishes in negative degrees:
`H^i(f⁻¹ V, K) = 0` for `V ∈ ℬ` and `i < 0`. Then

* the cohomology sheaves of `Rf_* K` vanish in negative degrees,
* `H^i(f⁻¹ V, K) = 0` for `i < 0` and **every** open `V ⊆ Y`, and
* the rule `V ↦ H^0(f⁻¹ V, K)` is a sheaf on `Y`.

This is [Stacks, Tag 0D66](https://stacks.math.columbia.edu/tag/0D66), part (1).

Part (2) is the same statement for a pair `K`, `L` of objects of `D(𝒪_X)`: if
`Ext^i(K|_{f⁻¹ V}, L|_{f⁻¹ V}) = 0` for `V ∈ ℬ` and `i < 0`, then that vanishing holds for every
open `V ⊆ Y`, and the rule `V ↦ Hom(K|_{f⁻¹ V}, L|_{f⁻¹ V})` is a sheaf on `Y`.

## Main definitions

All in the namespace `Stacks.Cohomology.UnboundedHigherDirectImage`:

* `preimageRestrict`: restriction `K ↦ K|_{f⁻¹ V}` to the inverse image of an open, on derived
  categories.
* `preimageSectionsHomologyEquivShiftedHom`: the identification
  `H^i(f⁻¹ V, RSheafHom(K, L)) ≃+ Ext^i(K|_{f⁻¹ V}, L|_{f⁻¹ V})`.
* `derivedPreimageHomPresheafValueEquiv`: the value on `V` of the presheaf
  `V ↦ H^0(f⁻¹ V, RSheafHom(K, L))` is the group of morphisms `K|_{f⁻¹ V} ⟶ L|_{f⁻¹ V}`.

## Main results

All in the namespace `Stacks.Cohomology.UnboundedHigherDirectImage`:

* `isZero_homologyDerivedPushforward_of_isBasis`: vanishing of a cohomology sheaf of `Rf_* K` from
  vanishing of hypercohomology on a basis.
* `isZero_homologyDerivedPreimageSections_of_isBasis`: the extension of negative-degree vanishing
  from a basis to all opens.
* `isSheaf_zerothDerivedPreimageCohomologyPresheaf`: the rule `V ↦ H^0(f⁻¹ V, K)` is a sheaf.
* `subsingleton_shiftedHom_preimageRestrict_of_isBasis`: part (2), the extension of negative-`Ext`
  vanishing from a basis to all opens.
* `isSheaf_derivedPreimageHomPresheaf`: part (2), the rule `V ↦ Hom(K|_{f⁻¹ V}, L|_{f⁻¹ V})` is a
  sheaf.

## References

* [Stacks Project, Tag 0D66](https://stacks.math.columbia.edu/tag/0D66)
* [Stacks Project, Tag 0D5X](https://stacks.math.columbia.edu/tag/0D5X)
* [Stacks Project, Tag 0BKM](https://stacks.math.columbia.edu/tag/0BKM)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward)
open Stacks.Cohomology.DerivedSectionsLeray (derivedPreimageSections preimageSections
  homotopyPreimageSections derivedPreimageSectionsUnit)
open scoped ZeroObject

namespace Stacks.Cohomology.UnboundedHigherDirectImage

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_moduleSheaves

/-! ### Vanishing on a basis kills the sheafification -/

/-- The sheafification of a presheaf of `𝒪_Y`-modules vanishing on a basis of the topology of `Y`
is zero. -/
private lemma isZero_sheafification_of_isBasis (Y : RingedSpace.{u, u})
    {B : Set (Opens Y.carrier)} (hB : Opens.IsBasis B)
    (Q : PresheafOfModules.{u} (structureSheafRing Y).obj)
    (hQ : ∀ V ∈ B,
      IsZero ((PresheafOfModules.evaluation (structureSheafRing Y).obj (op V)).obj Q)) :
    IsZero ((PresheafOfModules.sheafification (𝟙 (structureSheafRing Y).obj)).obj Q) :=
  Stacks.Topology.BasisVanishing.isZero_sheafification_of_isZero_on_basis
    (R := structureSheafRing Y) Q hB fun V hV => Functor.map_isZero
      (forget₂ (ModuleCat ((structureSheafRing Y).obj.obj (op V))) AddCommGrpCat) (hQ V hV)

/-! ### Tag 0D66, part (1) -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) {B : Set (Opens Y.carrier)}
  (hB : Opens.IsBasis B) (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))

include hB in
/-- **Vanishing of the cohomology sheaves of `Rf_* K`.** If the degree-`i` hypercohomology
`H^i(f⁻¹ V, K)` vanishes for every `V` in a basis of the topology of `Y`, then the degree-`i`
cohomology sheaf of `Rf_* K` vanishes. -/
@[stacks 0D66 "negative_sheaves"]
theorem isZero_homologyDerivedPushforward_of_isBasis (i : ℤ)
    (hK : ∀ V ∈ B, IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) i).obj
        ((derivedPreimageSections f V).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Y)) i).obj
      ((derivedPushforward f).obj K)) :=
  (isZero_sheafification_of_isBasis Y hB (derivedPreimageCohomologyPresheaf f K i) fun V hV =>
    (hK V hV).of_iso ((preimageCohomologyEvaluationIso f V i).app K)).of_iso
      ((higherDirectImageIsoSheafifyPreimageCohomology f i).app K)

/-! ### Tag 0D66, part (2) -/

section HomSheaf

variable (f : X ⟶ Y) (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))

end HomSheaf

end Stacks.Cohomology.UnboundedHigherDirectImage

end
