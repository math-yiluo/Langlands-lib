# Nowhere density is local on an open cover

Module `StacksCore.Topology.NowhereDense.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that a subset which is nowhere dense in each member of an open cover is nowhere dense.

`nowhere_dense_local`: let `U : ι → Set X` be a family of open subsets covering `X`, and `T ⊆ X`. If for every `i` the set `T ∩ U i`, encoded as the preimage of `T` under the inclusion `U i → X`, is nowhere dense in the subspace `U i`, then `T` is nowhere dense in `X`.

Proof: for the inclusion of an open subset, preimages commute with closure and with interior (Mathlib's `IsOpenMap.preimage_closure_eq_closure_preimage` and `IsOpenMap.preimage_interior_eq_interior_preimage`). A point in the interior of the closure of `T` lies in some `U i`, hence in the interior of the closure of `T ∩ U i` within `U i`, which is empty.

Watch: in the hypothesis, `T ∩ U i` is a subset of the subtype `U i`, given as a preimage, not a subset of `X`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03HP](https://stacks.math.columbia.edu/tag/03HP) | `nowhere_dense_local` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Topology/NowhereDense/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
