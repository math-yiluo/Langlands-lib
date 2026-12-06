# Transport of essential constancy

Module `StacksFrontier.CategoryTheory.EssentiallyConstant.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An essential-constancy witness for an ind-object is preserved by postcomposition with any functor `G` (`IsEssentiallyConstantWith.map`, witness `G.map r`), by a natural isomorphism of diagrams (`IsEssentiallyConstantWith.precompose`), and by reindexing along a full essentially surjective functor (`IsEssentiallyConstantWith.whisker_of_essSurj`). Together these give `IsEssentiallyConstantInd.of_equivalence`: if `M` is essentially constant, so is any `N ≅ e ⋙ M ⋙ G` with `e` an equivalence of index categories. `exists_isIso_of_equivalence` adds that if the witnessing cocone of `M` has an invertible component at `i₀`, the transported one has an invertible component at any `j₀` with `e.obj j₀ ≅ i₀`.

`exists_isEssentiallyConstantWith_of_isColimit_coyoneda`: for a filtered diagram, if every covariant Hom functor sends a cocone to a colimit cocone of sets, then the cocone has an essential-constancy witness; no smallness is assumed. The identity of the vertex lifts to a stage by joint surjectivity, giving the splitting; equality in the filtered Hom-colimit gives the needed eventual factorization.

The module docstring also announces the dual statements for pro-objects and the transport along full functors into a filtered category (Tag 05T5); these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/EssentiallyConstant/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 6 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
