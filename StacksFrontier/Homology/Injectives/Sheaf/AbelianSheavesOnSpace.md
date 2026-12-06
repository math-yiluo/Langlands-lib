# Enough injectives for abelian sheaves on a topological space

Module `StacksFrontier.Homology.Injectives.Sheaf.AbelianSheavesOnSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space `X : TopCat.{u}`, the instance `abelianSheaf_enoughInjectives` states that `TopCat.Sheaf AddCommGrpCat.{max u v} X`, the category of abelian sheaves on `X`, has enough injectives. The site of open subsets has small cover categories, so it admits sheafification with values in abelian groups and its abelian sheaves form a Grothendieck abelian category; the enough-injectives theorem for Grothendieck abelian categories then applies.

The module docstring also announces that the injective embeddings can be chosen functorially; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01DG](https://stacks.math.columbia.edu/tag/01DG) | `abelianSheaf_enoughInjectives` | enough injectives |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/Sheaf/AbelianSheavesOnSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.abelianSheaf_hasFunctorialInjectiveEmbeddings`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
