# Flat inverse limits and finite tensor products

Module `StacksFrontier.RingTheory.AdicCompletion.Flat.TensorLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be Noetherian and take a countable inverse system of A-modules whose n-th term is flat over A/Iⁿ with compatible scalar action. Suppose successive transition maps are surjective. Then `flat_limit_and_tensor_limit_of_flat_quotients` proves that the inverse limit is flat over A and, for any finite A-module Q, the natural map Q⊗lim Mₙ→lim(Q⊗Mₙ) is invertible.

The proof controls kernels in the tensor towers using flatness at the quotient levels and the Artin–Rees lemma for a submodule of a finite module; the transitions make the relevant kernel terms eventually die. It compares first with finite free tensors, then uses finite module presentations and the lift to the limit to get the comparison and flatness criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0912](https://stacks.math.columbia.edu/tag/0912) | `flat_limit_and_tensor_limit_of_flat_quotients` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/Flat/TensorLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
