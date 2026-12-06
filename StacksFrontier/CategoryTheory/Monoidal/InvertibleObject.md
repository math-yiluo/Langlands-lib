# Tensor inverses and tensor equivalences

Module `StacksFrontier.CategoryTheory.Monoidal.InvertibleObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `CategoryTheory.MonoidalCategory.HasInverse` for an object X gives Y and isomorphisms `X ⊗ Y ≅ 𝟙_ C`, `Y ⊗ X ≅ 𝟙_ C`. `IsInvertible` is existence of these data. `HasInverse.inv_iso` compares two inverses by inserting the unit and reassociating the tensor product.

`HasInverse.tensorLeftEquivalence` and `HasInverse.tensorRightEquivalence` give the two tensoring equivalences with quasi-inverse given by tensoring with Y on the corresponding side. Conversely, `hasInverse_of_tensorLeft_isEquivalence` uses an essential preimage Y of the unit for left tensoring by X; full faithfulness and associativity recover `Y ⊗ X ≅ 1` from `X ⊗ Y ≅ 1`. Only this converse, from the left tensor functor, is in the file: the module docstring announces the equivalence of invertibility with either tensoring functor being an equivalence, which the file does not prove.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FFN](https://stacks.math.columbia.edu/tag/0FFN) | `HasInverse` |  |
| [0FFN](https://stacks.math.columbia.edu/tag/0FFN) | `IsInvertible` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/InvertibleObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.MonoidalCategory.hasInverse_of_tensorRight_isEquivalence`, `CategoryTheory.MonoidalCategory.invertible_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
