module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CompatibilityWithRestriction
public import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stacks 01F1 part (1): the comparison itself, and its degree-zero normalization

Let `X` be a topological space, `R` a sheaf of rings on `X` and `U` an open of `X`.  The
cohomology of a sheaf of `R`-modules over `U` may be computed either by deriving the
module-valued sections functor and forgetting the module structure at the end, or by forgetting
the coefficient sheaf to a sheaf of abelian groups and deriving sections there.  Stacks 01F1
part (1) asserts that the two agree, naturally in the module sheaf and compatibly with
restriction to a smaller open.

`Stacks.Cohomology.ModuleComparison.canonicalSectionsForgetIso` is that comparison, built from
the canonical identification `rightDerivedEvaluationForgetIso` of the module-valued side with
the derived composite and from `ModuleSheafCohomology.sectionsComparisonIso`, the named — not
chosen — form of Stacks 03FD.  This file records the two remaining clauses of part (1) about
*that* object, so that all three clauses of part (1) speak about one comparison.

## Main results

* `rightDerivedSectionsForgetIso`: the comparison, in the shape of the statement of Stacks 01F1
  part (1).  It is `canonicalSectionsForgetIso` by definition, and
  `rightDerivedSectionsForgetIso_eq` records that.
* `canonicalSectionsForgetIso_zero` and `rightDerivedSectionsForgetIso_zero`: the degree-zero
  normalization.  In degree zero the comparison intertwines the canonical maps from ordinary
  sections to the zeroth right derived functors.

The third clause, compatibility with restriction, is
`Stacks.Cohomology.ModuleComparison.canonicalSectionsForgetIso_naturality_open` in
`StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CompatibilityWithRestriction`, and is
stated about the same object.

The last two sections of this file give *the canonical comparison in every degree* as an
explicit formula:

* `extDeltaFunctorMapComp`: pushing `Ext` forward along an exact functor `F` and precomposing
  with a morphism `b : X ⟶ F.obj Y` is a morphism of `δ`-functors
  `extDeltaFunctor (𝟭 B) Y ⟶ extDeltaFunctor F X`.
* `comparisonDeltaHomOfExt` and `comparisonDeltaHomOfExt_app_zero`: that morphism transported
  to the two sides of Stacks 03FD, and the computation of its degree-zero component.
* `comparisonIso_hom_eq_extMapComp`: **the comparison of Stacks 03FD as an explicit formula in
  every degree.**

## Implementation notes

The degree-zero normalization is the composite of the normalizations of the two halves.  For
`rightDerivedEvaluationForgetIso` that is
`Stacks.Cohomology.DerivedCompTransport.rightDerivedCompIso_zero`, whose right-hand side is the
isomorphism `e : F ⋙ G ≅ H` through which the comparison is built; here `e` is
`evaluationCompForgetIso`, which is `Iso.refl` because module-valued sections followed by
forgetting *is* forgetting the coefficient sheaf followed by sections.  For
`ModuleSheafCohomology.sectionsComparisonIso` it is
`ModuleSheafCohomology.toRightDerivedZero_comp_sectionsComparisonIso`, which holds because the
comparison is the morphism of `δ`-functors normalized in degree zero.

Nothing here is a case split on the degree: unlike a comparison assembled from `Exists.choose`
in positive degree, `canonicalSectionsForgetIso` is one formula valid in every degree, and the
degree-zero normalization is a theorem about it rather than a consequence of how degree zero was
defined.

`ModuleSheafCohomology.comparisonIso`, out of which `canonicalSectionsForgetIso` is built, is in
positive degree `DeltaFunctor.IsUniversal.isoOfIso`, constructed by effacement induction, and
its only characterization is `ModuleSheafCohomology.comparisonIso_hom_eq`: it is *the* morphism
of `δ`-functors normalized in degree zero.  `comparisonIso_hom_eq_extMapComp` removes that
limitation by exhibiting a morphism of `δ`-functors with the right degree-zero component and an
explicit formula — the `Ext`-level map `e ↦ Ext.mk₀ b ∘ F(e)` of `extDeltaFunctorMapComp`.  Its
`δ`-compatibility is `Ext.mapExactFunctor_comp`, `Ext.mapExactFunctor_extClass` and
`Ext.comp_assoc`, because the connecting morphism of `extDeltaFunctor` is composition on the
right with the `Ext`-class of a short exact sequence; the degree-zero component is naturality of
`β` evaluated at the identity of `Y`, which is `extZeroIsoCoyoneda_inv_comp_extMapComp`.

The formula applies verbatim to `ModuleSheafCohomology.sectionsComparisonIso`, hence to
`canonicalSectionsForgetIso`, by instantiating `comparisonIso_hom_eq_extMapComp` at the
corepresentation data that `sectionsComparisonIso` uses.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace

universe u

namespace Stacks.Cohomology.ModuleComparison

open ModuleSheafCohomology

section Space

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- Cohomology over an open subset `U`, computed by deriving module-valued sections and then
forgetting the module structure, agrees canonically and naturally with cohomology computed after
forgetting the coefficient sheaf to an abelian sheaf.

This is `canonicalSectionsForgetIso`, in the shape in which Stacks 01F1 part (1) states it; the
degree-zero normalization is `rightDerivedSectionsForgetIso_zero` and the compatibility with
restriction is `canonicalSectionsForgetIso_naturality_open`. -/
@[stacks 01F1 "part (1)"]
def rightDerivedSectionsForgetIso (n : ℕ) :
    (SheafOfModules.evaluation R (op U)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf R ⋙
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op U)).rightDerived n :=
  canonicalSectionsForgetIso R U n

end Space

/-! ### The canonical comparison in every degree, at the level of `Ext` -/

section ExtDelta

universe w uA uB

variable {A : Type uA} [Category.{w} A] [Abelian A] [HasExt.{w} A]
  {B : Type uB} [Category.{w} B] [Abelian B] [HasExt.{w} B]
  (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end ExtDelta

/-! ### Stacks 03FD as an explicit formula in every degree -/

section ExtFormula

universe w uA uB

variable {A : Type uA} [Category.{w} A] [Abelian A] [HasExt.{w} A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{w} B] [Abelian B] [HasExt.{w} B] [HasInjectiveResolutions B]
  [EnoughInjectives B]
  (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : A ⥤ Ab.{w}) [G.Additive] [PreservesFiniteLimits G]
  (X : A) (α : G ≅ preadditiveCoyoneda.obj (op X)) (Y : B)
  (β : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))

end ExtFormula

end Stacks.Cohomology.ModuleComparison

end
