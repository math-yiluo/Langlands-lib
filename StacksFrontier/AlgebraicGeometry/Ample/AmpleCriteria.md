# Invertibility under tensor products and powers

Module `StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules over the indicated sheaf of rings on a site, `tensorProduct_isInvertible` shows that a tensor product of invertible sheaves is invertible, by composing the tensor equivalences. `isInvertible_of_tensor_isInvertible` shows that if M⊗N is invertible, then M is invertible: an inverse P of the product gives N⊗P as an inverse of M by associativity. For invertible L, `tensorPower_isInvertible` proves invertibility of L to every integer tensor power, starting with the unit and using the successor formula in both directions. No geometric ampleness criterion is asserted here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CT](https://stacks.math.columbia.edu/tag/01CT) | `tensorProduct_isInvertible` | tensor_invertible |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Ample/AmpleCriteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
