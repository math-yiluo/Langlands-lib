# A common extension of two field extensions

Module `StacksCore.RingTheory.Flat.FaithfullyFlat.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that two extensions of a field have a common extension field, obtained as a quotient of their tensor product by a maximal ideal.

`exists_common_extension` takes a commutative semiring `K`, a commutative ring `E`, a commutative semiring `F`, `K`-algebra structures on `E` and `F`, and the hypothesis that `E ⊗[K] F` is nontrivial. It gives a field `M`, in universe `max v w`, with algebra structures over `K`, `E` and `F` such that `K → E → M` and `K → F → M` are scalar towers, so that the maps `E → M` and `F → M` agree on `K`.

The proof takes a maximal ideal `m` of `E ⊗[K] F` and sets `M = (E ⊗[K] F) ⧸ m`.

Watch for: the statement is more general than the tag, which is about fields. For fields, the docstring notes, nontriviality of `E ⊗[K] F` is supplied by Mathlib's instance `Module.FaithfullyFlat.lTensor_nontrivial`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H7K](https://stacks.math.columbia.edu/tag/0H7K) | `exists_common_extension` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/Flat/FaithfullyFlat/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
