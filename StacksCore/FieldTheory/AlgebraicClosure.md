# Relative algebraic closure

Module `StacksCore.FieldTheory.AlgebraicClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an extension of fields `E/F`, `IsAlgClosedIn F E` means `algebraicClosure F E = ⊥`: every element of `E` algebraic over `F` belongs to the image of `F`. This is relative algebraic closedness, not a claim that `E` is algebraically closed.

If `K/k` is essentially of finite type, `finiteDimensional_algebraicClosure_of_essFiniteType` gives the instance that the relative algebraic closure `k̄` of `k` in `K` is finite-dimensional over `k`. A transcendence basis `s` of `K/k̄` is also one of `K/k`; essential finite type then makes the algebraic extension `K/k(s)` finite, hence `k̄(s)/k(s)` finite. The rational-function-field comparison `MvRatFunc.finite_iff` descends this finiteness to `k̄/k`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037I](https://stacks.math.columbia.edu/tag/037I) | `IsAlgClosedIn` | 2 |
| [037J](https://stacks.math.columbia.edu/tag/037J) | `finiteDimensional_algebraicClosure_of_essFiniteType` |  |
| [037I](https://stacks.math.columbia.edu/tag/037I) | `algebraicClosure` | (1) |
| [037I](https://stacks.math.columbia.edu/tag/037I) | `mem_algebraicClosure_iff` | (1), correctness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/FieldTheory/AlgebraicClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `instIsAlgClosedSubtypeMemIntermediateFieldAlgebraicClosure_stacksCore`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
