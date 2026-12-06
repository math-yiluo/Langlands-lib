# Multiplying local sections of iterated tensor powers

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.LocalPowerProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on Y, `Stacks.AlgebraicGeometry.NatTensorPowLocalMul.localMulSections` multiplies a section of `L ^⊗ n` and a section of `L ^⊗ m`, on the same open, to a section of `L ^⊗ (n + m)` for natural exponents `n, m`. It transports multiplication for the integer-indexed tensor powers through the degreewise comparison of powers.

`map_localMulSections` shows this product commutes with restriction, by naturality of the comparison in each direction and compatibility of the integer-indexed product with restriction. `localMulSections_top` identifies the product on the whole scheme with `Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections`, using compatibility of that product with the comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/LocalPowerProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
