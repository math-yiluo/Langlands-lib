# Finite-type approximation relative to an open

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.Induction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be quasi-compact and quasi-separated, and U ⊆ S a quasi-compact open. Suppose U is the vertex of a limiting cone over a diagram D indexed by the order dual of a nonempty directed preorder, with affine transitions and stages locally of finite type and quasi-compact over the terminal scheme. `exists_finiteTypeApproximation` (Tag 07RN) says that a finite-type approximation of S compatible with D on U, in the sense of `Scheme.FiniteTypeApproximation`, exists; `finiteTypeApproximationOfIsLimit` chooses one. Both apply the imported `Scheme.FiniteTypeApproximation.nonempty_of_isLimit`, which extends the approximation across a finite affine cover by the one-affine-open step. The approximation is relative to the given limiting cone, not just an unrelated inverse system with limit S. The index preorder lives in the universe of the schemes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07RN](https://stacks.math.columbia.edu/tag/07RN) | `finiteTypeApproximationOfIsLimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/Induction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
