# Cocones over spans and zigzags

Module `StacksFrontier.CategoryTheory.Filtered.SpanCocones`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The properties `HasSpanCocone J` and `HasCoequalizingHom J` say respectively that every span has a commuting cocone and that every pair of parallel arrows can be made equal after postcomposition. `exists_cocone_of_zigzag`: if `HasSpanCocone J` holds and there is a zigzag between two objects, there are arrows from both objects to a common target. The proof is by induction on the zigzag, extending the common target across the next arrow by composition or by taking a span cocone.

The module docstring announces that under both properties every connected component is filtered; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VI 6.4 | `HasSpanCocone` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Filtered/SpanCocones.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.ConnectedComponents.mk_eq_mk_of_hom`, `CategoryTheory.isFiltered_component_of_cocone_and_coequaliser`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
