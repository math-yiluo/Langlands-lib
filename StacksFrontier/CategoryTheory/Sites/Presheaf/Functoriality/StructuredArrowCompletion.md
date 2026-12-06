# Span and parallel-pair completions over a functor

Module `StacksFrontier.CategoryTheory.Sites.Presheaf.Functoriality.StructuredArrowCompletion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If C has fibre products and equalizers and u:C→D preserves them, the opposite of the structured-arrow category for arrows V→u(X) has cocones on spans and coequalizing morphisms for parallel pairs. The proof works before taking opposites: in the span case the map from V to the fibre product's image comes from its universal property, and in the parallel case the map from V factors through the equalizer's image. The theorem `structuredArrow_op_span_and_parallelPair_completion` does not assert that the indexing category is nonempty.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00X4](https://stacks.math.columbia.edu/tag/00X4) | `structuredArrow_op_span_and_parallelPair_completion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Presheaf/Functoriality/StructuredArrowCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
