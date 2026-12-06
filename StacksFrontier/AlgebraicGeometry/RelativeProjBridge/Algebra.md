# Sheaf-level data for a nonnegatively graded algebra

Module `StacksFrontier.AlgebraicGeometry.RelativeProjBridge.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SheafBilinearMap` consists of a bilinear map on sections over each open, linear over the section ring in both arguments and compatible with restrictions. `SheafGradedAlgebra` has a sheaf of `𝒪_S`-modules `piece n` for each `n : ℤ` and such maps `mul i j` from pieces `i` and `j` to piece `i + j`. Its unit is a restriction-compatible family of sections `one U` of degree `0`; associativity, the unit laws and commutativity hold on sections as heterogeneous equalities (`HEq`), since the degrees of the two sides, such as `(i + j) + k` and `i + (j + k)`, agree only propositionally. Negative pieces are zero, and each piece is quasi-coherent (an instance). This is the sheaf-level situation datum of Tag 01NN; the file proves nothing and constructs neither the section rings nor the relative Proj.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `SheafGradedAlgebra` | the situation datum, on the sheaf-level bilinear-multiplication substrate |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjBridge/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
