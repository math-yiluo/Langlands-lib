# Chase's criterion for products of flat modules

Module `StacksFrontier.RingTheory.Coherent.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `IsCoherentRing.tfae_flat_pi` proves equivalence of coherence of R, flatness of products of flat modules, and flatness of all products of copies of R. The indexing sets and test modules are in the universe of R. Coherence makes the finitely generated ideals used in the flatness test finitely presented, so tensor with them commutes with products. In the converse direction, flatness of the products of copies of R yields the product comparison needed for finite presentation of those ideals. The two directions use, respectively, `TensorProduct.piRightHom_rTensor_apply` and `TensorProduct.piScalarRightHom_rTensor_apply`, naturality of the two comparison maps in the left tensor factor.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05CZ](https://stacks.math.columbia.edu/tag/05CZ) | `IsCoherentRing.tfae_flat_pi` | Test data in the universe of `R`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Coherent/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
