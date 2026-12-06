# Support of pullback of a finite-type module

Module `StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`SheafOfModules.supp_pullback` identifies the support of the pullback of a finite-type sheaf of modules `F` on `X` along any morphism of schemes `f : Y ⟶ X` with the inverse image of the support of `F`; quasi-coherence is not assumed. Here support is the set of points where the stalk is nonzero. At a point `y`, the pullback stalk is the scalar extension of the stalk at `f y`, which is finite, along the local homomorphism of stalk rings (Stacks Tag 0098). A finite module over a local ring is nonzero exactly when its scalar extension along a local homomorphism is nonzero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056J](https://stacks.math.columbia.edu/tag/056J) | `supp_pullback` | pullback_support |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/SupportPullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
