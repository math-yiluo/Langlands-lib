# Pullback commutes with tensor products

Module `StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of ringed spaces, `pullbackTensorIso` identifies pullback of the tensor product of two module sheaves with tensor product of their pullbacks, naturally in both factors. The forward map is the canonical comparison. Its stalk map is identified with the isomorphism distributing extension of scalars over a tensor product. The identification checks on germs of pure tensors, and bijectivity on every stalk (`bijective_comparisonStalkMap`) implies invertibility of the sheaf map (`isIso_comparison`, and as instances `isIso_comparisonNatTrans_app`). The module docstring names a lemma on the forward map of `pullbackTensorIso` that is not in the file; the forward map is the comparison by definition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CD](https://stacks.math.columbia.edu/tag/01CD) | `pullbackTensorIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensorIso/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensorIso.pullbackTensorIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
