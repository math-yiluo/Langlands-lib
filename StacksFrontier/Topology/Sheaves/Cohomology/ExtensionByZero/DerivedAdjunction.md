# Adjunctions between exact functors on derived categories

Module `StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one definition, `CategoryTheory.Adjunction.mapDerivedCategory`. Let C and D be abelian categories with derived categories (`HasDerivedCategory`), and F : C ⥤ D, G : D ⥤ C additive functors that preserve finite limits and finite colimits, that is, exact functors. An adjunction F ⊣ G then induces an adjunction D(F) ⊣ D(G) between the functors `F.mapDerivedCategory` and `G.mapDerivedCategory` that F and G induce on the unbounded derived categories. It is obtained by applying F ⊣ G degreewise to cochain complexes and passing to the localizations at the quasi-isomorphisms (`Adjunction.localization`), using that D(F) and D(G) commute with the localization functors.

The module docstring is about extension by zero j_! and restriction j^* along an open subset of a ringed space and announces that D(j_!) ⊣ D(j^*), the exactness of both functors and a formula for the unit; none of these is in the file, which states only the general construction.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 5.1.3 | `mapDerivedCategory` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/DerivedAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.mapDerivedCategoryAdjunction_unit_app_Q`, `Stacks.ExtensionByZero.exists_derivedJShriek_restriction_adjunction`, `Stacks.ExtensionByZero.jShriek_additive_and_exact`, `Stacks.ExtensionByZero.jStar_additive_and_exact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
