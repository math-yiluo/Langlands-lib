# Terms of stupid truncation from below

Module `StacksFrontier.Algebra.Homology.Embedding.StupidTruncHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integer cochain complex K in a category with zero objects and zero morphisms, `isZero_X_stupidTrunc_embeddingUpIntGE` shows that the stupid truncation σ≥ᵃK along `ComplexShape.embeddingUpIntGE a` has zero terms in degrees n < a, since they are outside the image of the embedding. `isIso_ιStupidTrunc_embeddingUpIntGE_f` shows that the inclusion `stacksιStupidTrunc` of σ≥ᵃK into K is an isomorphism in each degree n ≥ a, which is the image of n − a. These statements concern the terms of the complexes; the results on cohomology announced in the module docstring (isomorphism above a, surjectivity in degree a, and the general criteria behind them) are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.16 | `isZero_X_stupidTrunc_embeddingUpIntGE` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Embedding/StupidTruncHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `HomologicalComplex.epi_homologyMap_of_isIso_f`, `HomologicalComplex.epi_homologyMap_ιStupidTrunc_embeddingUpIntGE`, `HomologicalComplex.isIso_homologyMap_of_isIso_f`, `HomologicalComplex.isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE`, `HomologicalComplex.isIso_ιStupidTrunc_embeddingUpIntGE_f_next`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
