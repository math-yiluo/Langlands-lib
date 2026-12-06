# Free maps on one-step dévissages and dimension drop

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep.FreeMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent finite-type module on an affine scheme, `exists_freeMap_isIso_residueField` obtains a map from a finite free sheaf that is invertible after pullback to the residue field at a given point. Choose a basis of the finite-dimensional fibre, lift its vectors to module generators at the residue point, and use compatibility of affine associated sheaves with scalar extension. `freeTildeIso` identifies the associated sheaf of a finite free module with the finite free sheaf, and `isIso_pullback_map_tilde` shows that a module map whose base change to a field is bijective gives an isomorphism of associated sheaves after pullback to the spectrum of that field.

In a one-step dévissage of a quasi-coherent finite-type F for f : X → S locally of finite type, `exists_freeMap_isIso_genericFiber` applies this to π_* G on the affine smooth auxiliary scheme Y and the image of an arbitrary point ξ of the fibre of g over s. The rank is positive: otherwise that point would miss the fibre support, and the resulting strict dimension drop would contradict the dévissage dimension equality. `dim_support_cokernel_fiber_lt` applies to any map into π_* G invertible over that residue field, not necessarily one from a free sheaf. The cokernel has finite type and misses the specified point (`notMem_supp_cokernel_of_isIso`); its support on the irreducible finite-dimensional smooth fibre is a proper closed subset, hence has smaller dimension than the original fibre support (`topologicalKrullDim_supp_lt_of_notMem`).

The supporting dimension comparisons use affine localization and preservation of support dimension under integral scalar restriction (`supportDim_eq_of_isIntegral`). On an affine scheme Spec R, `supp_tilde` identifies the support of the associated sheaf of a module with the module's support, and `topologicalKrullDim_supp_eq_supportDim` and `topologicalKrullDim_support` give its dimension as the support dimension of the finite module of sections.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HF](https://stacks.math.columbia.edu/tag/05HF) | `exists_freeMap_isIso_genericFiber` | existence of the generically invertible map |
| [05HF](https://stacks.math.columbia.edu/tag/05HF) | `dim_support_cokernel_fiber_lt` | dimension of the cokernel support |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/FreeMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
