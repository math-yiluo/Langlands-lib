# Two comparisons for right derived functors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive left exact functor `F` between abelian categories with derived categories, the source having enough injectives and the relevant right derived functor existing, right acyclicity of an object `M` in this library's sense (`F.stacksRightAcyclic M`) is equivalent to vanishing of each positive natural-degree right derived functor at it (`rightAcyclic_iff_isZero_rightDerived`). Left exactness provides the degree-zero comparison, and the proof translates vanishing between the integer and natural indexings.

For an additive functor `F` on a category with injective resolutions followed by an additive homology-preserving functor `G`, right derivation in a natural degree commutes with that postcomposition objectwise: `G` of the `i`-th right derived functor of `F` at `Z` is isomorphic to the `i`-th right derived functor of `F ⋙ G` at `Z` (`rightDerived_comp_iso_of_preservesHomology`, stated as the existence of an isomorphism). The same injective resolution computes both sides, and the second functor commutes with its cohomology.

The module docstring announces that a totally acyclic sheaf of modules is acyclic for global sections, with the supporting comparisons of global sections; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 0.4 | `rightAcyclic_iff_isZero_rightDerived` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicGlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.globalSectionsUnderlyingIso`, `Stacks.Cohomology.isTotallyAcyclic_rightAcyclic_globalSections`, `Stacks.Cohomology.isTotallyAcyclic_rightAcyclic_moduleGlobalSections`, `Stacks.Cohomology.isZero_rightDerived_moduleGlobalSections_of_isTotallyAcyclic`, `Stacks.Cohomology.moduleSectionsCone`, `Stacks.Cohomology.moduleSectionsConeIsLimit`, `Stacks.Cohomology.moduleSectionsLimitIso`, `Stacks.Cohomology.moduleSectionsLimitIso_naturality`, `Stacks.Cohomology.subsingleton_ext_constantSheaf_of_isTotallyAcyclic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
