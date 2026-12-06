# Dimension of a proper quotient of a local ring

Module `StacksFrontier.RingTheory.KrullDimension.QuotientHeight`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A proper quotient of a commutative local ring is local, and its dimension can be read from the original maximal ideal.

`IsLocalRing.ringKrullDim_quotient_eq_height_map_maximalIdeal` takes a commutative local ring S and an ideal I with `h : I ≠ ⊤`. It identifies the Krull dimension of S/I with the height of the image of the maximal ideal of S in S/I. The proof uses locality of the nonzero quotient, identifies its maximal ideal via the surjective quotient map, and applies the local-ring formula for dimension.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/KrullDimension/QuotientHeight.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
