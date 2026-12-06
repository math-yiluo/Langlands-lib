# Finite quotients of projective twists

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CoherentQuotientOfTwists`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective n-space over an affine scheme S, let F be a quasi-coherent module sheaf of finite type. For any integer k, `exists_epi_biproduct_tensorPowModule` gives an epimorphism onto F from a finite direct sum of twists, with every twist degree ≤ k (Tag 01YS, assertion 1).

The proof applies the quotient-by-negative-twists theorem to the ample hyperplane sheaf with bound −k, then translates the resulting degree inequality. The twists are the integer tensor powers `tensorPowModule` of the hyperplane sheaf, and neither a Noetherian base nor coherence is assumed. The module docstring also announces the coherent form and a short exact sequence with quasi-coherent kernel; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YS](https://stacks.math.columbia.edu/tag/01YS) | `exists_epi_biproduct_tensorPowModule` | assertion (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/CoherentQuotientOfTwists.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.exists_epi_biproduct_of_isCoherent`, `Stacks.ProjectiveSpace.exists_shortExact_biproduct_tensorPowModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
