# Covering by objects with a given property

Module `StacksFrontier.CategoryTheory.Sites.WeaklyContractible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a site (C, J) and an object property P, `GrothendieckTopology.HasEnoughObjects` requires, for every U in C, a family (Uᵢ → U)_{i ∈ I} generating a J-covering sieve with P(Uᵢ) for all i. The index type I lies in the morphism universe of C. The condition is on the generated sieve, not on the arrows of the given family forming a sieve themselves. Through the file's `variable` block the definition also takes `[Small.{v} C]` and `[HasSheafify J (Type v)]` as instance arguments, although its statement does not use them. The module docstring also announces weakly contractible objects and results on them, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [090L](https://stacks.math.columbia.edu/tag/090L) | `HasEnoughObjects` | (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/WeaklyContractible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.GrothendieckTopology.HasEnoughWeaklyContractibleObjects`, `CategoryTheory.GrothendieckTopology.IsWeaklyContractible`, `CategoryTheory.GrothendieckTopology.isWeaklyContractible_bot`, `CategoryTheory.GrothendieckTopology.isWeaklyContractible_iff_hasRightInverse`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
