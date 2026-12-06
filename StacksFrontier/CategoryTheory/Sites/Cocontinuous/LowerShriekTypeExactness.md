# Pointwise evaluation of left Kan extensions

Module `StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekTypeExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : A ⥤ E` and `G : A ⥤ H` be functors. Assume `H` has colimits indexed by the costructured-arrow category `CostructuredArrow L X` at every `X : E`, and that each functor `A ⥤ H` admits a left Kan extension along `L`. Then `Stacks.Sites.LowerShriek.lanPointwise` equips the chosen left Kan extension `L.lan.obj G`, with its unit, with the pointwise universal property at `X`. The definition applies the criterion for a left Kan extension to be pointwise under these colimit hypotheses.

`Stacks.Sites.LowerShriek.lanEvaluationIsoColim` identifies evaluation of the left Kan extension at `X`, naturally in `G`, with the colimit of `G` restricted along the projection `CostructuredArrow.proj L X`. It assembles the pointwise isomorphisms, checking naturality on the colimit inclusions. The module docstring announces the left exactness of lower shriek on sheaves of sets; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cocontinuous/LowerShriekTypeExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Sites.LowerShriek.colim_preservesPullbacks_of_essentiallySmall`, `Stacks.Sites.LowerShriek.costructuredArrow_isFilteredOrEmpty`, `Stacks.Sites.LowerShriek.isAlmostDirected_of_isFilteredOrEmpty`, `Stacks.Sites.LowerShriek.isCofilteredOrEmpty_of_products_equalizers`, `Stacks.Sites.LowerShriek.isMorphismOfSites_of_coversTop`, `Stacks.Sites.LowerShriek.sheafPullback_preservesFiniteLimits_of_coversTop`, `Stacks.Sites.LowerShriek.sheafPullback_preservesPullbacks`, `Stacks.Sites.LowerShriek.sheafPullback_preservesTerminal_of_coversTop`, `Stacks.Sites.LowerShriek.subsingleton_colimit_of_filteredOrEmpty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
