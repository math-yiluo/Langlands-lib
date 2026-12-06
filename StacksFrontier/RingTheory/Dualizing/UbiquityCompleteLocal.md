# Dualizing complexes over complete local rings

Module `StacksFrontier.RingTheory.Dualizing.UbiquityCompleteLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Dualizing.exists_isNormalizedDualizingComplex_of_isPrecomplete_maximalIdeal` constructs a normalized dualizing complex over a Noetherian local ring precomplete for its maximal ideal. Cohen structure writes the ring as a quotient of a regular local power series ring over a field or Cohen ring. A shift of the regular module gives a normalized dualizing complex there, and derived Hom along the finite local quotient transports it. `Dualizing.exists_isDualizingComplex_of_isPrecomplete_maximalIdeal` (Tag 0BFR) forgets the normalization. Precompleteness suffices because for a Noetherian local ring the Hausdorff property is automatic; the complexes live in `D(ModuleCat.{u} A)`, modules of the size of `A`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BFR](https://stacks.math.columbia.edu/tag/0BFR) | `exists_isDualizingComplex_of_isPrecomplete_maximalIdeal` | Noetherian complete local rings |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UbiquityCompleteLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
