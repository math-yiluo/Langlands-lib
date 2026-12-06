# Čech cohomology for an affine-intersection cover

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.CechAffineCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Ui : I → X.Opens` cover an open `U` of a scheme `X`, with `⨅ k, Ui (s k)` an affine open for every nonempty finite tuple `s` of indices. For a quasi-coherent `F`, `isIso_cechCohomologyToCohomology_of_isAffineOpen` shows that the canonical map from the Čech cohomology of this covering to the cohomology over `U` is an isomorphism of `Γ(U, 𝒪_X)`-modules in every natural degree ([Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)). Affineness of the intersections is a hypothesis; separatedness is not assumed.

By [Tag 01XB](https://stacks.math.columbia.edu/tag/01XB), positive-degree cohomology vanishes on each intersection. `isZero_rightDerived_evaluation_of_isZero_Hgroup`, for any sheaf of rings on a topological space, transfers this vanishing from the abelian-group-valued `Hgroup` to the module-valued right derived functor of sections, since a module with zero underlying group is zero. The acyclic-cover comparison ([Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)) then gives the result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XD](https://stacks.math.columbia.edu/tag/01XD) | `isIso_cechCohomologyToCohomology_of_isAffineOpen` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.1 | `isIso_cechCohomologyToCohomology_of_isAffineOpen` |  |
| EGA | III 1.4.2 | `isIso_cechCohomologyToCohomology_of_isAffineOpen` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/CechAffineCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
