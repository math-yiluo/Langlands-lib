module

public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic
public import StacksFrontier.AlgebraicGeometry.SectionRingGeometric.GlobalSections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.NonvanishingSections.TensorRestriction
public import StacksFrontier.Algebra.DirectSum.ExternalGrading
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The two section rings of an invertible sheaf of modules have the same graded carrier

For an invertible sheaf of modules `L`, the graded ring `Γ_*(X, L) = ⨁_{n ≥ 0} Γ(X, L^{⊗ n})` of
[Stacks, Tag 01CV] has two realisations:

* `Stacks.GradedSections.sectionRing L = ⨁_{n ≥ 0} (𝟙_ C ⟶ L^{⊗ n})`, on morphisms out of the
  monoidal unit and the iterated tensor products `Stacks.TensorPowers.natTensorPow`;
* `Stacks.SheafOfModules.sectionRing O hO L = ⨁_{n ≥ 0} Γ(L^{⊗ n}, ⊤_C)`, on sections over the
  terminal object of the site and the tensor powers
  `Stacks.SheafOfModules.TensorPower.tensorPower` of [Stacks, Tag 01CU].

This file constructs an isomorphism of graded additive groups between them.

## Main definitions

* `Stacks.SectionRingProjTheta.powIso`: the degreewise comparison of the two tensor-power
  families in nonnegative degree, `L^{⊗ n}` in the `natTensorPow` spelling against `L^{⊗ n}` in
  the `tensorPower` spelling.
* `Stacks.SectionRingProjTheta.powSectionsAddEquiv`: the degreewise comparison of the carriers.
* `Stacks.SectionRingProjTheta.sectionRingAddEquiv`: the comparison of the two section rings, as
  an additive isomorphism.
* `Stacks.SectionRingProjTheta.schemeSectionRingAddEquiv` and
  `Stacks.SectionRingProjTheta.sectionSiteSectionRingAddEquiv`: the same for an invertible
  `𝒪_X`-module on a scheme, the second with the structure sheaf spelled as
  `Stacks.SheafOfModules.sectionSiteRing`.

## Main results

* `Stacks.SectionRingProjTheta.sectionRingAddEquiv_of` and
  `Stacks.SectionRingProjTheta.sectionRingAddEquiv_symm_of`: the comparison on a homogeneous
  element, in both directions.
* `Stacks.SectionRingProjTheta.map_summand_eq_sectionRingGrading`: the comparison carries the
  `n`-th homogeneous piece of one ring onto the `n`-th homogeneous piece of the other.
* `Stacks.SectionRingProjTheta.map_grading_eq_sectionRingGrading`: the same for the grading
  `Stacks.AmpleFiniteAvoidance.grading` of a scheme.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Limits Opposite
open Stacks.SheafOfModules.TensorSheafification

open scoped DirectSum

universe v u w

namespace Stacks.SectionRingProjTheta

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasTerminal C]
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (structureRingPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.braidedCategory

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  [AlgebraicGeometry.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

/-- The degreewise comparison of the two tensor-power families, in the nonnegative degree the
section ring is graded over. -/
def powIso (n : ℕ) :
    Stacks.TensorPowers.natTensorPow L n ≅
      Stacks.SheafOfModules.TensorPower.tensorPower 𝒪 h𝒪 L (n : ℤ) :=
  eqToIso (AlgebraicGeometry.SheafOfModules.tensorPow_natCast 𝒪 h𝒪 L n).symm ≪≫
    (Stacks.PowerFamilyBridge.natIso 𝒪 h𝒪 L n).symm

/-! ### The comparison is graded -/

/-! ### Schemes -/

section Scheme

open AlgebraicGeometry

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory

variable {X : Scheme.{u}} (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]

end Scheme

end Stacks.SectionRingProjTheta

end
