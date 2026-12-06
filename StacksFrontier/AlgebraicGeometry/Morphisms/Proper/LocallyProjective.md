# Properness of locally projective morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isProper_of_isLocallyProjective` states that a morphism `f : X → S` that is locally projective in the projective-bundle sense is proper. The proof passes to the equivalent local H-projectivity formulation, with closed embeddings into projective spaces locally on the base, and uses properness for that formulation.

`StacksIsProjective.isProper` applies this to a globally projective morphism by taking the one-open cover of the base. The global hypothesis here is `StacksIsProjective`, not the predicate for a global closed embedding into a projective space.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WC](https://stacks.math.columbia.edu/tag/01WC) | `isProper_of_isLocallyProjective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Proper/LocallyProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective.isProper` is `AlgebraicGeometry.StacksIsProjective.isProper` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
