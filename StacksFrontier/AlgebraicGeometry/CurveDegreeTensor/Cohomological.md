# Degree of the tensor product on a proper curve

Module `StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Cohomological`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an arbitrary scheme, `SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf` proves that the tensor product of finite locally free modules of constant ranks `m` and `n` is finite locally free of constant rank `m · n`. It uses local freeness of the tensor product and computes its fibre ranks by the tensor comparison on stalks.

Let `X` be a proper curve over a field `k` (`[StacksIsCurve k f] [IsProper f]` for `f : X ⟶ Spec k`), with the bound `dim X ≤ 1` supplied as the argument `hdim`. For `E` and `V` finite locally free of constant ranks `n` and `m`, `curveDegree_tensorSheaf_eq_add` gives

`deg(E ⊗ V) = m · deg(E) + n · deg(V)`.

The Euler-characteristic formula on the curve gives `χ(E ⊗ V) = m · deg(E) + n · χ(V)`, using the generic fibre rank of `V`. Substituting `deg(W) = χ(W) − rk(W) · χ(𝒪_X)` and the rank of the tensor product yields the result. Properness supplies finite-dimensional cohomology, so there is no separate finiteness assumption. The degree theorem here has the curve hypothesis, unlike the rank theorem.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AYX](https://stacks.math.columbia.edu/tag/0AYX) | `curveDegree_tensorSheaf_eq_add` | on a proper curve; the whole tag, on a proper scheme of dimension at most one, is AlgebraicGeometry.curveDegree_tensorSheaf_eq_add_of_topologicalKrullDim_le_one |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveDegreeTensor/Cohomological.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
