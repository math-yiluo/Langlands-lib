# Finite presentations of tensor products

Module `StacksFrontier.AlgebraicGeometry.TensorFinitePresentation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The sheaf tensor product of two finitely presented module sheaves on a ringed space is finitely presented. The construction builds presentations on the intersections of the covers on which the factors are presented.

`tensorPresentationOver` takes presentations of `F|_U` and `G|_U` on the slice site and presents `(F ⊗ G)|_U`. `tensorPresentationOverInf` starts with presentations on different opens `U` and `V` and presents the tensor on `U ⊓ V`.

`TensorProduct.tensorPresentation_isFinite` shows that tensoring two finite presentations on a site with the requisite sheafification yields a finite presentation. Its generator index is the product of the two generator indices. Its relations are indexed by the disjoint union of the products of each factor's relation index with the other factor's generator index. The two restricted variants also preserve finiteness.

`tensorSheaf_isFinitePresentation` gives finite presentation of the tensor sheaf when both factors are finitely presented. The proof restricts the factor presentations to pairwise intersections of their covering opens, tensors the presentations and transports them along `AlgebraicGeometry.tensorRestrictionIso`. These intersections cover.

The ringed-space statement uses `RingedSpace.{u, u}` and the library's sheafified tensor. It covers the finite-presentation tensor assertion of Tag 01CE.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CE](https://stacks.math.columbia.edu/tag/01CE) | `tensorSheaf_isFinitePresentation` | tensor_finite_presentation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorFinitePresentation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
