# Multiplication of sections of integer tensor powers

Module `StacksFrontier.AlgebraicGeometry.TensorPowerDivision.LocalProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on X and `n, m ∈ ℤ`, `Stacks.TensorPowerDivision.localMulBilinear` gives the bilinear sheaf multiplication from the powers of degrees `n, m` to the power of degree `n + m`. `localMul` evaluates it on two sections over the same open. `map_localMul` shows restriction sends their product to the product of their restrictions, by naturality of the bilinear multiplication. The statement includes negative degrees. The module docstring also announces associativity, commutativity, the interchange law and a formula for products of quotients, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerDivision/LocalProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 3 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
