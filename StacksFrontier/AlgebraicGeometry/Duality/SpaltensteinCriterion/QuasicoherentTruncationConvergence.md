# Derived convergence of lower truncations

Module `StacksFrontier.AlgebraicGeometry.Duality.SpaltensteinCriterion.QuasicoherentTruncationConvergence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a complex E on a scheme X with quasi-coherent cohomology, at `HasDerivedCategory.standard`, take the tower of truncations τ_{≥ −n} E. Assume the product of its terms exists, and let L be presented by a distinguished triangle L ⟶ ∏ τ_{≥ −n} E ⟶ ∏ τ_{≥ −n} E whose second map has components the n-th projection minus the transition map applied to the (n+1)-st projection. `isIso_to_isDerivedLimit_truncGETower` shows that any map E ⟶ L whose composites with the projections are the canonical truncation maps is invertible. The proof applies an abstract convergence criterion to the basis of affine opens, using vanishing of higher sections of quasi-coherent modules on affine opens, which `isZero_evaluationRightDerived_of_isAffineOpen` states in module-valued form.

The module docstring also announces a comparison of two readings of sections over an open; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D3](https://stacks.math.columbia.edu/tag/08D3) | `isIso_to_isDerivedLimit_truncGETower` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/SpaltensteinCriterion/QuasicoherentTruncationConvergence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.evaluationCompForgetIsoSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
