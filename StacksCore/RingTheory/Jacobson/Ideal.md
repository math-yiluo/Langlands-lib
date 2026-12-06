# Ideals contained in the Jacobson radical

Module `StacksCore.RingTheory.Jacobson.Ideal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal `I` of a commutative ring `R`, `Ideal.le_ringJacobson_iff_isUnit_one_add` states that `I ≤ Ring.jacobson R` if and only if `1 + x` is a unit for every `x ∈ I`. The proof uses the elementwise criterion that `x` belongs to the Jacobson radical precisely when every `1 + xy` is a unit. In one direction take `y = 1`; in the other apply the given condition to `xy ∈ I`.

The module docstring also states that an element whose image in `R ⧸ I` is a unit is a unit; that result is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AME](https://stacks.math.columbia.edu/tag/0AME) | `le_ringJacobson_iff_isUnit_one_add` | (1) ⇔ (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/Jacobson/Ideal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Ideal.isUnit_of_isUnit_quotient_mk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
