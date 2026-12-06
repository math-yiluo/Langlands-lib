# Site axioms and cardinal-bounded covering families

Module `StacksFrontier.CategoryTheory.Sites.Pretopology.SmallSubsite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A covering family is a target equipped with an indexed family of arrows into it. The predicate `IsSite` on a class of such families joins three requirements: singleton isomorphism covers, stability under composing covers, and existence of base-change covers formed by pulling back the members of a cover. Only the pullbacks required by the last axiom are assumed to exist. The definition `Covering.CombEquiv` compares two families over equal targets by matching their arrows with equality of their sources.

The predicate `CovBounded` restricts the given class of covers to those whose indexing types have cardinal at most κ. This is a definition, not a proof that a bounded class satisfies the site axioms or is set-sized.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00VH](https://stacks.math.columbia.edu/tag/00VH) | `IsSite` | Stacks' definition of a site: no fibre products beyond those of axiom (3). |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 4.2.5 | `IsoCond` |  |
| SGA | 3 IV 4.2.5 | `CompositionCond` |  |
| SGA | 4 VI 8.3.7 | `CompositionCond` |  |
| SGA | 3 IV 4.2.5 | `BaseChangeCond` |  |
| SGA | 4 II 1.3 | `BaseChangeCond` |  |
| SGA | 4 II 1.3 | `IsSite` |  |
| SGA | 3 IV 4.2.5 | `IsSite` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Pretopology/SmallSubsite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 7 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
