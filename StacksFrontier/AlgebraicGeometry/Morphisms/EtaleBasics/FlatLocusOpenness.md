# Openness of the flat locus of a finite-type morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.FlatLocusOpenness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If f : X ⟶ Y is locally of finite type and Y locally Noetherian, `AlgebraicGeometry.isOpen_setOf_isFlatAt_of_isLocallyNoetherian` shows that the points where f is flat form an open subset of X. The source is locally Noetherian, so 𝒪_X is coherent. Flatness of f at x is relative flatness of this module at x, to which openness of the coherent-module flat locus applies.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0255](https://stacks.math.columbia.edu/tag/0255) | `isOpen_setOf_isFlatAt_of_isLocallyNoetherian` | flat locus of the morphism |
| [0255](https://stacks.math.columbia.edu/tag/0255) | `AlgebraicGeometry.isOpen_setOf_coherent_flatOverAt` | relative flat locus of a coherent module |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.1.1 | `isOpen_setOf_isFlatAt_of_isLocallyNoetherian` | F = O_X case |
| SGA | 1 IV 6.10 | `isOpen_setOf_isFlatAt_of_isLocallyNoetherian` | F = O_X case |
| EGA | IV 11.1.6 | `isOpen_setOf_isFlatAt_of_isLocallyNoetherian` | M = C = B case |
| EGA | IV 11.3.1 | `isOpen_setOf_isFlatAt_of_isLocallyNoetherian` | Noetherian, F = O_X |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/EtaleBasics/FlatLocusOpenness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
