# Closed nowhere dense sets and open maps

Module `StacksCore.Topology.NowhereDense.OpenMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves both parts of Tag 03HR, on preimages of closed nowhere dense sets under open maps.

- `isClosedNowhereDense_preimage_of_isOpenMap` (part 1): if `f : X → Y` is continuous and open and `T ⊆ Y` is closed and nowhere dense, then `f ⁻¹' T` is closed and nowhere dense.
- `isClosedNowhereDense_preimage_iff_of_surjective_isOpenMap` (part 2): if moreover `f` is surjective, then `T` is closed and nowhere dense iff `f ⁻¹' T` is.

Proof: a closed set is nowhere dense iff its complement is open and dense (Mathlib's `isClosed_isNowhereDense_iff_compl`). Preimages under a continuous open map keep open dense sets open and dense. For the converse, a continuous open surjection is a quotient map, so it detects open sets, and the image of a dense set under a continuous surjection is dense.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03HR](https://stacks.math.columbia.edu/tag/03HR) | `isClosedNowhereDense_preimage_of_isOpenMap` | (1) |
| [03HR](https://stacks.math.columbia.edu/tag/03HR) | `isClosedNowhereDense_preimage_iff_of_surjective_isOpenMap` | (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Topology/NowhereDense/OpenMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
