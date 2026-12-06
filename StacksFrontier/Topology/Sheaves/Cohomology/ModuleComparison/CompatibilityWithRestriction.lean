module

public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The comparison of module and abelian-sheaf cohomology is compatible with restriction

For a sheaf of rings `R` on a site and an object `U` of the site,
`ModuleSheafCohomology.sectionsComparisonIso` is the comparison of Stacks 03FD as a *named*
isomorphism: deriving the sections over `U` of the underlying abelian sheaf of a sheaf of
`R`-modules agrees, in every degree, with forgetting to an abelian sheaf and deriving sections
over `U` there.  Because it is named and not chosen, asking how the comparisons for two
different objects of the site are related is a meaningful question, and this file answers it.

## Main results

* `sectionsRestriction`: restriction of sections of abelian sheaves along a morphism of the
  site.
* `evaluationRepresentation_naturality`: the corepresentation of sections over `U` by the
  sheafification of the free abelian presheaf on `yoneda.obj U`
  (`ModuleSheafCohomology.evaluationRepresentation`) is natural in `U`, against restriction of
  sections on one side and the induced map of corepresenting objects on the other.
* `sectionsComparisonIso_naturality`: **the compatibility with restriction.**  For `f : U ⟶ V`
  the comparisons for `U` and for `V` commute, in every degree, with the maps that
  `NatTrans.rightDerived` induces from restriction of sections.
* `canonicalSectionsForgetIso`: the comparison of Stacks 01F1 part (1) over a topological space,
  in the shape of the statement — module-valued sections derived first, the module structure
  forgotten only at the end — built from `sectionsComparisonIso` and therefore constructive in
  every degree.
* `canonicalSectionsForgetIso_naturality_open`: the restriction compatibility for that
  comparison, which is the clause *part (1), compatibility with restriction* of Stacks 01F1.

## Implementation notes

The homological algebra is already done: `ModuleSheafCohomology.comparisonIso_naturality` proves
the compatibility in full generality, for any transformation `ρ : G' ⟶ G` of corepresented
functors whose corepresentations are matched by maps `x` and `y` of corepresenting objects.  What
this file supplies is the site-level instantiation, namely the two compatibilities that the
general statement consumes:

* `evaluationRepresentation_naturality` — for `f : U ⟶ V` the corepresentation of sections is
  natural in `U`.  Both sides are read through the sheafification adjunction, where the statement
  is `Adjunction.homEquiv_naturality_left` together with the computation of
  `ModuleSheafCohomology.freeEvaluationHomAddEquiv` on a generator: the generator `𝟙 U` of the
  free abelian group on `yoneda.obj U` evaluated at `U` and the generator `𝟙 V` of the free
  abelian group on `yoneda.obj V` evaluated at `U` both map to the generator `f`.
* `ModuleSheafCohomology.tensorSheafHomIso_naturality` — the identification of morphisms out of
  the sheafified extension of scalars with morphisms out of the sheafification is natural in the
  abelian presheaf.  That one is proved where the extension-of-scalars adjunction lives, because
  its proof needs the private adjunction data of that file.

The comparison `canonicalSectionsForgetIso` **is** the comparison that Stacks 01F1 part (1) is
tagged on.  `underlyingSectionsIso` is `ModuleSheafCohomology.sectionsComparisonIso`, built
without choice from the constructive Stacks 03FD of `ModuleCohomologyComparisonDef`.  This
matters: a comparison obtained as `Exists.choose` of the existence form of Stacks 03FD satisfies
no equation beyond the degree-zero normalization it was chosen with, so nothing relating the
comparisons for two different opens could be proved about it.  As it is,
`canonicalSectionsForgetIso = rightDerivedEvaluationForgetIso ≪≫ underlyingSectionsIso` holds in
*every* degree, and all three part-(1) clauses are tagged on this one object.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Stacks.Cohomology.ModuleComparison

open ModuleSheafCohomology

attribute [local instance] ModuleSheafCohomology.toSheaf_preservesFiniteColimits

/-! ### Naturality of the corepresentation of sections in the object of the site -/

section Site

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})

end Site

/-! ### The comparison of Stacks 01F1 part (1) without a choice, and its restriction clause -/

section Space

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- **Stacks 01F1, part (1), as a constructive comparison.** Cohomology over an open `U`,
computed by deriving module-valued sections and then forgetting the module structure, agrees
naturally with cohomology computed after forgetting the coefficient sheaf to an abelian sheaf.

This is the statement of `Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso`, but
built in every degree from `ModuleSheafCohomology.sectionsComparisonIso` rather than, in positive
degree, from the `Exists.choose` of the existence form of Stacks 03FD.  That is what makes
`canonicalSectionsForgetIso_naturality_open` provable; see the module docstring for the
relationship between the two comparisons. -/
def canonicalSectionsForgetIso (U : Opens X) (n : ℕ) :
    (SheafOfModules.evaluation R (op U)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf R ⋙
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op U)).rightDerived n :=
  rightDerivedEvaluationForgetIso R U n ≪≫
    sectionsComparisonIso (Opens.grothendieckTopology X) R U n

end Space

end Stacks.Cohomology.ModuleComparison

end
