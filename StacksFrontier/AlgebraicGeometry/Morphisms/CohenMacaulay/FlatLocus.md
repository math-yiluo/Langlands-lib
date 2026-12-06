# Openness of the relative flat locus

Module `StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FlatLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally finitely presented morphism and a quasi-coherent module of finite presentation on its source, the points where the module stalk is flat over the base stalk (`IsFlatOverAt`) form an open set (`isOpen_setOf_flatOverAt`). An isomorphism of modules gives a linear equivalence of stalks (`moduleStalkLinearEquiv`) and so preserves the flatness condition (`flatOverAt_iff_of_iso`); restriction along an open immersion preserves finite presentation (`finitePresentation_restrict`) and the flatness condition. On compatible affine charts the stalk condition becomes flatness of the localization of the section module relative to the base ring at the corresponding prime. Apply the algebraic openness result there, and transfer the opens back to the scheme.

The module docstring also announces a global form of `flatOverAt_iff_of_iso`; the file does not hold it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0399](https://stacks.math.columbia.edu/tag/0399) | `isOpen_setOf_flatOverAt` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IV 6.10 | `isOpen_flat_tilde_stalk` | special case |
| SGA | 3 VIB 13.1 | `isOpen_flat_tilde_stalk` | (i), special case |
| EGA | IV 11.3.1 | `isOpen_setOf_flatOverAt` | U open |
| EGA | IV 15.4.1 | `isOpen_setOf_flatOverAt` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FlatLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatOver_iff_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
