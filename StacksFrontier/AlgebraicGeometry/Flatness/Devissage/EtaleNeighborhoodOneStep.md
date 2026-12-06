# One-step dévissage after elementary étale neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.EtaleNeighborhoodOneStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f locally of finite type and F finite-type quasi-coherent, let x lie in the support of the module restricted to its fibre. The theorem `exists_etaleNeighborhood_oneStepDevissageAt` gives elementary étale neighbourhoods U of x and V of f(x) and a morphism U → V, locally of finite type, compatible with f and the distinguished points, with a one-step dévissage of the pullback of F to U at the distinguished point of U (Tag 05H6).

The proof starts from an elementary dévissage, transports the support and its local dimension along the étale comparison map of fibres, and bounds the dimension of the new fibre support by that of the fibres of the smooth map, using that the support of a direct image along a closed immersion lies in its image and that the finite map is integral. `topologicalKrullDim_fiber_eq_of_smoothOfRelativeDimension` shows that a morphism smooth of relative dimension n with geometrically integral fibres has every fibre of dimension n. The file also proves `mem_supp_fiber_iff_mem_supp`: for a finite-type module, x lies in the support of its restriction to the fibre if and only if x lies in its support; and `fiberCongr` identifies the fibres over two equal points, compatibly with their inclusions (`fiberCongr_hom_fiberι`). The resulting statement is about one step, not a complete chain.

The converse that the module docstring announces, that such neighbourhoods exist only at points of the fibre support, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H6](https://stacks.math.columbia.edu/tag/05H6) | `exists_etaleNeighborhood_oneStepDevissageAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/EtaleNeighborhoodOneStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.OneStepDevissageAt.mem_supp`, `AlgebraicGeometry.exists_etaleNeighborhood_oneStepDevissageAt_iff_mem_fiber_supp`, `AlgebraicGeometry.isEmpty_oneStepDevissage_of_supp_eq_empty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
