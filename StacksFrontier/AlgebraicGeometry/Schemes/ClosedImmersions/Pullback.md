# Base change of closed subspaces

Module `StacksFrontier.AlgebraicGeometry.Schemes.ClosedImmersions.Pullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of locally ringed spaces `f : X ⟶ Y`, the inverse image of a locally generated ideal sheaf on `Y` defines a closed subspace of `X`. Its inclusion is obtained by base change of the original closed subspace inclusion.

`pullbackIdeal f I i` is the image of the canonical map from `f^* I` to `𝒪_X`, where `i : I ⟶ 𝒪_Y`. The map `pullbackIdealInclusion` is the image inclusion. Given `hI`, the existence of local generators for `I`, `pullbackIdeal_locallyGenerated` gives local generators for the image. It takes local generators of the pullback module and maps them along the epimorphism to its image, which remains epic on the slices of the site. The data `pullbackClosedSubspace` use this local generation to cut out the inverse-image closed subspace.

With `i` a monomorphism and `hI` supplied, `restrictedMap` is the induced map to the original closed subspace. It is chosen from the existence statement `exists_restrictedMap`, and its compatibility with the two ambient inclusions is `restrictedMap_commutes`. The theorem `restrictedMap_isPullback` proves that this square is a pullback in locally ringed spaces.

The proof uses the factorization criterion on each subspace. For a map `a : T ⟶ X`, vanishing of the inverse-image ideal along `a` is equivalent to vanishing of the original ideal along `a ≫ f`. The pullback comparison and its compatibility with maps to the structure sheaves give this equivalence, using that `a^*` preserves the epimorphism from `f^* I` to its image. The resulting factorizations supply the universal map from any pullback cone, and their uniqueness gives the pullback property.

The module docstring also lists a uniqueness statement for the induced map, which is not in the file.

## References

Stacks Project, Tag 01HQ for inverse-image closed subspaces, Tag 01HP for the factorization criterion and Tag 01B3 for local generation of the pullback module.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HQ](https://stacks.math.columbia.edu/tag/01HQ) | `pullbackIdeal_locallyGenerated` | local generation |
| [01HQ](https://stacks.math.columbia.edu/tag/01HQ) | `restrictedMap` | restricted map |
| [01HQ](https://stacks.math.columbia.edu/tag/01HQ) | `restrictedMap_commutes` | commutative square |
| [01HQ](https://stacks.math.columbia.edu/tag/01HQ) | `restrictedMap_isPullback` | fibre square |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Schemes/ClosedImmersions/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 20 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.restrictedMap_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
