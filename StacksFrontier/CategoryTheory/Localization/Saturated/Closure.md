# Morphism classes recovered from their localization

Module `StacksFrontier.CategoryTheory.Localization.Saturated.Closure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`MorphismProperty.invertedClosure W` consists of the morphisms f for which `W.Q.map f` is an isomorphism, `W.Q` being the localization functor (`mem_invertedClosure_iff`). `satClosure W` consists of the f admitting g and h with `f ≫ g` and `h ≫ f` in W. `invertedClosure_eq_satClosure` identifies them when W has both calculi of fractions. The two witnesses give a right and a left inverse after localization; conversely, expressing the localized inverse as a left fraction and as a right fraction and cancelling produces the witnesses.

`IsSaturatedMultiplicative W'` means that W' is multiplicative and that `f ≫ g` and `g ≫ h` in W' force g in W'; a saturated system satisfies it (`IsSaturated.isSaturatedMultiplicative`). Still assuming both calculi on W, this condition applied to the witnesses gives `invertedClosure_le_of_isSaturatedMultiplicative` for any such W' containing W. `invertedClosure_le_of_isSaturated` specializes this to saturated W', and `IsSaturated.invertedClosure_eq` gives `invertedClosure W = W` for saturated W. The inclusion `W ≤ invertedClosure W` is `le_invertedClosure`, which needs no calculus of fractions.

The module docstring also announces that `invertedClosure` is itself a saturated multiplicative system; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05Q9](https://stacks.math.columbia.edu/tag/05Q9) | `invertedClosure_eq_satClosure` |  |
| [05Q9](https://stacks.math.columbia.edu/tag/05Q9) | `le_invertedClosure` |  |
| [05Q9](https://stacks.math.columbia.edu/tag/05Q9) | `invertedClosure_le_of_isSaturated` |  |
| [05Q9](https://stacks.math.columbia.edu/tag/05Q9) | `IsSaturated.invertedClosure_eq` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 5.5.4.1 | `invertedClosure` | partial |
| SGA | 5 V 2.4.5 | `invertedClosure` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/Saturated/Closure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 18 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.MorphismProperty.hasLeftCalculusOfFractions_invertedClosure`, `CategoryTheory.MorphismProperty.hasRightCalculusOfFractions_invertedClosure`, `CategoryTheory.MorphismProperty.isSaturatedMultiplicative_invertedClosure`, `CategoryTheory.MorphismProperty.isSaturated_invertedClosure`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
