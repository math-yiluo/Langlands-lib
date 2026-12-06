# Turning stagewise comparisons into isomorphisms at unions

Module `StacksFrontier.Homology.DerivedCategory.SubcomplexEnlargement.UnionOfSubcomplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A directed family of subcomplexes covering every element of the ambient complex gives a colimit diagram (`familyIsColimit`; for a sequence of maps with exhausting images, `isColimit_familyCocone_sequence`). The file constructs these diagrams using termwise submodules (`SubcomplexFamily`, `familyDiagram`, `familyCocone`) and shows how a monic map identifies the source with its range subcomplex (`toRangeFamily_isIso`). For a map of filtered diagrams of modules it gives criteria in both directions: if the induced map of colimits is invertible and the index category is directed enough for a cardinal `κ` bounding the stage, one later stage kills the kernel and covers the image (`exists_stage_killing_kernel_and_covering_image`); conversely, such later stages for every stage make the map of colimits invertible (`isIso_colimMap_of_stagewise`, `isIso_of_stagewise_kernel_and_image`).

The theorem `isIso_comparison_of_stagewise_union` treats compatible countable unions of subcomplexes on both sides of a derived comparison. Assuming the indicated cohomology functor on the source preserves the sequential colimit, the comparison is invertible if kernel elements die at the next stage and images of target classes at the next stage are in the next comparison's image. These conditions imply injectivity and surjectivity on cohomology of the union, not on each stage.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/UnionOfSubcomplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 29 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SubcomplexEnlargement.SubcomplexFamily.map_comp`, `Stacks.SubcomplexEnlargement.SubcomplexFamily.map_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
