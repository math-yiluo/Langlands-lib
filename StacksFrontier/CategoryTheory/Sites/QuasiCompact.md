# Quasi-compact objects of a site

Module `StacksFrontier.CategoryTheory.Sites.QuasiCompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `IsQuasiCompactObject` requires every indexed family generating a covering sieve of U to admit a covering refinement mapping into only finitely many of the original family's indices. The refining family itself need not have finitely many indices. Families are indexed in universe `max u v`. The file defines quasi-compactness for objects of a site only; the module docstring also announces quasi-compact sheaves and topoi and a result on the trivial topology, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [090H](https://stacks.math.columbia.edu/tag/090H) | `IsQuasiCompactObject` | A quasi-compact object of a site: every covering is refined by one that factors through only finitely many of its members. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VI 1.1 | `IsQuasiCompactObject` |  |
| SGA | 6 II 2.1.1 | `IsQuasiCompactObject` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/QuasiCompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.GrothendieckTopology.IsQuasiCompactTopos`, `CategoryTheory.GrothendieckTopology.isQuasiCompactObject_bot`, `CategoryTheory.Sheaf.IsQuasiCompact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
