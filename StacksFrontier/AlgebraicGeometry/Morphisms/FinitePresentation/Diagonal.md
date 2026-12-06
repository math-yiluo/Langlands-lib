# Local finite presentation of the diagonal

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Diagonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Y locally of finite type, `stacks_locallyOfFinitePresentation_diagonal` shows that the diagonal X → X ×_Y X is locally of finite presentation (Tag 0818). Compose the diagonal with the first projection. The composite is the identity and thus locally of finite presentation; the projection is locally of finite type by base change of f. The finite-presentation cancellation criterion gives the result. The finite presentation of the diagonal of a quasi-separated f, which the module docstring announces, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0818](https://stacks.math.columbia.edu/tag/0818) | `stacks_locallyOfFinitePresentation_diagonal` | local finite-presentation assertion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.4.1.2 | `stacks_locallyOfFinitePresentation_diagonal` | Delta loc. of fin. pres. |
| EGA | IV 1.4.3.1 | `stacks_locallyOfFinitePresentation_diagonal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/Diagonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finitePresentation_diagonal`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.locallyOfFinitePresentation_diagonal` is `AlgebraicGeometry.stacks_locallyOfFinitePresentation_diagonal` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
