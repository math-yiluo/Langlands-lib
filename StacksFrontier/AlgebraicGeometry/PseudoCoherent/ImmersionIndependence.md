# Finite type of the top cohomology of a pseudo-coherent object

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.ImmersionIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K be an m-pseudo-coherent object of the derived category of 𝒪_X-modules on a ringed space X (rings and space in one universe) with Hⁱ(K) = 0 for i > m. `isFiniteType_homology_of_isPseudoCoherentFrom` proves that Hᵐ(K) is of finite type (Stacks 08DN part (1)). Near each point a strictly perfect approximation 𝒫 → E|_U of a complex E representing K is an isomorphism on cohomology above m and an epimorphism in degree m. Exact restriction and the vanishing hypothesis therefore force the cohomology of 𝒫 to vanish above m, and `exists_isDirectSummandOfFiniteFree_restrict_cycles` makes its degree-m cycles Zᵐ(𝒫) a direct summand of a finite free module after restriction to a smaller open W. The retraction, the map Zᵐ(𝒫) → Hᵐ(𝒫) and the approximation compose to an epimorphism from a finite free module onto the restriction of Hᵐ(K) to W.

`restrictComplexHomologyIso` and `derivedHomologyIso` give the restriction and localization comparisons used here, and `retractRestrictModulesOfLE` carries a retract over an open of U to the restrictions to W. `equivOverUnitIso`, `equivOverFreeIso` and `exists_epi_free_over_of_epi_finiteFree` transfer the local epimorphism to the slice form in which finite type is phrased.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DN](https://stacks.math.columbia.edu/tag/08DN) | `isFiniteType_homology_of_isPseudoCoherentFrom` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/ImmersionIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
