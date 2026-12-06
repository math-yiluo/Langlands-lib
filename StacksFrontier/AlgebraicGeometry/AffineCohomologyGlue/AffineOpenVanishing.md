# Finite standard covers and cohomology of affine schemes

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyGlue.AffineOpenVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`standardCovers X` is the set of finite standard coverings of the affine opens of `X`: coverings of an affine open `U` by the basic opens `X.basicOpen (g i)` of a finite family `g` of sections over `U` whose basic opens cover `Spec Γ(X, U)`, recorded with an equivalence of the index type with `Fin n`.

`exists_standardCover_refines`: every open covering of an affine open `U` is refined by a member of `standardCovers X` with carrier `U`. The sections on `U` whose basic opens lie in members of the given covering have basic opens covering `U`, so they generate the unit ideal and a finite subset already generates it. The resulting basic opens are the required refinement.

`cechCohomologyIsZero_of_mem_standardCovers`: for a quasi-coherent `F` and a covering in `standardCovers X`, Čech cohomology vanishes in every positive degree. This is [Stacks Project, Tag 01X9](https://stacks.math.columbia.edu/tag/01X9) transported along the reindexing of the covering by `Fin n`.

The vanishing on affine opens ([Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)), `Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen`, is imported and re-exported into this namespace, not reproved here. Its case `U = ⊤` for an affine scheme is `isZero_hgroup_of_isAffine`: `Hᵖ(X, F) = 0` for `p > 0` and `F` quasi-coherent.

The module docstring also announces that the members of a finite standard covering and the intersections in its Čech complex are affine opens; that result is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyGlue/AffineOpenVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AffineOpen.standardCovers_mem_affineOpens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
