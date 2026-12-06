module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomology of a product

Let `G : 𝒜 ⥤ ℬ` be a left exact additive functor between abelian categories, with `𝒜` having
enough injectives, and let `(F i)_{i ∈ I}` be a family of objects of `𝒜`.  The projections
`∏ F j ⟶ F i` induce comparison morphisms `R ⁱ G (∏ F j) ⟶ ∏ R ⁱ G (F j)`.  In degree `0` the
comparison is an isomorphism, because `R ⁰ G ≅ G` and `G` preserves the product.  In degree `1`
it is a monomorphism as soon as `I`-indexed products are exact in `ℬ`: embed each `F i` into an
injective object `J i`, compare the four-term exact sequence attached to
`0 ⟶ ∏ F i ⟶ ∏ J i ⟶ ∏ (J i / F i) ⟶ 0` with the product of the four-term exact sequences of
the `0 ⟶ F i ⟶ J i ⟶ J i / F i ⟶ 0`, and apply the four lemma.  The outer two comparison maps
are isomorphisms by the degree-zero statement, and the rightmost one is a monomorphism because
`R ¹ G` vanishes on the injective object `∏ J i`.

Applied to the module-valued sections functor over an open `U` of a topological space this is
the assertion that the canonical map from the degree-zero cohomology of a product of sheaves of
modules over `U` to the product of their degree-zero cohomologies is an isomorphism, and that
the corresponding map in degree one is injective.

## Main results

* `isIso_piComparison_rightDerivedPlus_zero`: the degree-zero comparison for a left exact
  additive functor is an isomorphism.
* `mono_piComparison_rightDerivedPlus_one`: the degree-one comparison for a left exact additive
  functor is a monomorphism.
* `isIso_piComparison_rightDerivedPlus_evaluation_zero` and
  `mono_piComparison_rightDerivedPlus_evaluation_one`: the two assertions for the cohomology of
  sheaves of modules over an open of a topological space.
* `isZero_hgroup_pi_one`: the consequence for cohomology groups — the first cohomology of a
  product of sheaves of modules over an open vanishes as soon as that of every factor does.

## References

* [Stacks Project, Tag 0D0A](https://stacks.math.columbia.edu/tag/0D0A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Stacks.Cohomology.ModuleComparison

universe u

section LeftExact

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  {I : Type*} [HasProductsOfShape I A] [HasProductsOfShape I B]
  [PreservesLimitsOfShape (Discrete I) G]

end LeftExact

section Space

attribute [local instance] HasDerivedCategory.standard

variable {X : Type u} [TopologicalSpace X]

end Space

/-! ### Vanishing of the first cohomology of a product -/

section Vanishing

attribute [local instance] HasDerivedCategory.standard

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The cohomology group `H^n(U, P)` vanishes exactly when the `n`-th right derived functor of
module-valued sections over `U` does. -/
theorem isZero_hgroup_iff_isZero_rightDerivedPlus_evaluation (U : Opens X) {m : ℤ} {n : ℕ}
    (hmn : m = n) (P : SheafOfModules.{u} O) :
    IsZero (Hgroup O U n P) ↔
      IsZero (((SheafOfModules.evaluation O (op U)).rightDerivedPlus m).obj P) := by
  have hiso : Hgroup O U n P ≅
      (forget₂ (ModuleCat.{u} (O.obj.obj (op U))) AddCommGrpCat.{u}).obj
        (((SheafOfModules.evaluation O (op U)).rightDerived n).obj P) :=
    ((rightDerivedEvaluationForgetIso O U n).app P).symm
  rw [DerivedIndexing.isZero_rightDerivedPlus_obj_iff _ hmn]
  exact ⟨fun h ↦ ModuleCat.isZero_iff_subsingleton.mpr
      (AddCommGrpCat.subsingleton_of_isZero (h.of_iso hiso.symm)),
    fun h ↦ ((forget₂ (ModuleCat.{u} (O.obj.obj (op U))) AddCommGrpCat.{u}).map_isZero h).of_iso
      hiso⟩

end Vanishing

end Stacks.Cohomology.ModuleComparison
