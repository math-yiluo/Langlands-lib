# Integer-graded Ext in a derived category

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category C with a chosen derived category, `CategoryTheory.DerivedCategory.Ext` X Y i is Hom in D(C) from X to Y[i], for any integer i. For A, B in C, `CategoryTheory.Abelian.zExt` A B i specializes this definition to the stalk complexes A[0] and B[0]. Both definitions use shifted Hom, with the shift on the target in this presentation. The Yoneda extensions mentioned in the module docstring are not defined here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06XQ](https://stacks.math.columbia.edu/tag/06XQ) | `DerivedCategory.Ext` |  |
| [06XQ](https://stacks.math.columbia.edu/tag/06XQ) | `Abelian.zExt` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.2.1 | `DerivedCategory.Ext` |  |
| SGA | 4½ Etat_0 3.2.1 | `Abelian.zExt` | degree-0 objects |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtAndYonedaExtensions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
