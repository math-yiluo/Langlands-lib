# Cohomology of module sheaves and underlying abelian sheaves

Module `StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a small site `(C, J)`, cohomology computed in the category of `R`-module sheaves agrees with cohomology computed after passage to underlying abelian sheaves. This applies to global sections and to sections over every object.

## Comparison and acyclicity

- `ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying` proves the existence of natural isomorphisms, in every degree, between deriving the composite of `SheafOfModules.toSheaf R` with sections and composing that forgetful functor with derived sections. `eSite` is the global comparison and `eU` the comparison over `U`. Both intertwine the canonical maps to the zeroth right-derived functors.
- `globalSectionsRepresentation` corepresents global sections of abelian sheaves by the constant sheaf on the universe lift of ℤ. `evaluationRepresentation` corepresents sections over `U` by the sheafification of the free abelian presheaf on `yoneda.obj U`.
- `tensorPresheaf` extends scalars objectwise by `R ⊗[ℤ] P`. `tensorPresheafHomAddEquiv` gives its adjunction on hom groups, and `tensorSheafHomIso` gives the corresponding corepresentation on sheaves. The supporting lemmas describe the unit, functoriality and naturality.
- `ext_eq_zero_of_isTorsionFree` gives vanishing of positive `Ext` from a sectionwise torsion-free abelian sheaf into the underlying abelian sheaf of an injective module sheaf. `ext_eq_zero_of_injective_toSheaf` specializes this to the object corepresenting sections over `U`.

Tensoring with `R` preserves the first monomorphism of a short exact sequence of abelian sheaves with sectionwise torsion-free quotient at the presheaf level. The tensor adjunction and injectivity give degree-one vanishing, and dimension shifting gives the higher vanishing. For the exact forgetful functor, `extComparisonIso` extends the degree-zero Hom isomorphism `tensorSheafHomIso` to all degrees of `Ext`, using the acyclicity input and universality of the two `extDeltaFunctor` constructions. `rightDerivedCoyonedaSuccIso` on both sides and the corepresentations then turn this into the comparison of derived sections in positive degree.

## Scope

The comparison uses a small category, with rings, modules and abelian groups in the site's universe. The abstract `extComparisonIso` takes `h` as the acyclicity input on images of injectives. The site comparison supplies `h` using the preceding `Ext` vanishing and gives a comparison separately for each `U`, natural in the module sheaf. The module docstring also lists an `Ext`-vanishing statement for right adjoints and a naturality lemma for `tensorSheafHomIso` that are not in the file.

Stacks Project Tag 03FD is the comparison, and Tag 03F2 is its degree-one case. The comments cite Tag 010U for universality and Tag 0787 for site examples. The references include SGA 4 V 3.5 for the comparison, SGA 3 XXIV 1.13 and SGA 4 V 2.1.1 for more general results, and SGA 4 Vbis 2.3.1 for free evaluation.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03FD](https://stacks.math.columbia.edu/tag/03FD) | `moduleSheafCohomologyIsoUnderlying` |  |
| [03F2](https://stacks.math.columbia.edu/tag/03F2) | `moduleSheafCohomologyIsoUnderlying` | the degree one case |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 2.1.1 | `extDeltaFunctor` | more general |
| SGA | 3 XXIV 1.13 | `nonempty_extFunctorObj_iso_rightDerived` | more general |
| SGA | 4 V 2.1.1 | `nonempty_extFunctorObj_iso_rightDerived` | more general |
| SGA | 4 Vbis 2.3.1 | `freeEvaluationHomAddEquiv` | partial |
| SGA | 4 V 3.5 | `moduleSheafCohomologyIsoUnderlying` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 55 declarations of the source file 52 are kept. The 3 left out are not needed by the results for which the extract is made: `ModuleSheafCohomology.ext_eq_zero_of_adjunction`, `ModuleSheafCohomology.tensorPresheafMap_app_tmul`, `ModuleSheafCohomology.tensorSheafHomIso_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
