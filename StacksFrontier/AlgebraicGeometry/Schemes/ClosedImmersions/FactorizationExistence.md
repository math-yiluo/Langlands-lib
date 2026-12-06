# Factoring through a closed subspace

Module `StacksFrontier.AlgebraicGeometry.Schemes.ClosedImmersions.FactorizationExistence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A map of locally ringed spaces factors through a closed subspace exactly when it kills the ideal cutting out that subspace. The vanishing condition is formulated as the zero map from the pulled-back ideal to the source structure sheaf.

For a monomorphism of module sheaves `j : J ⟶ 𝒪_X`, a realization `D : ClosedSubspaceData X J j` and a morphism `f : Y ⟶ X`, `exists_factorization_of_pullbackIdealMap_eq_zero` takes `hf : pullbackIdealMap f J j = 0` and obtains a map to `D.space` whose composite with `D.inclusion` is `f`. The theorem `factorsThrough_closedSubspace_iff` combines this with the existing implication from factorization to vanishing.

The construction uses the topological factorization furnished by `exists_base_factorization_of_pullbackIdealMap_eq_zero` and the map from the quotient structure sheaf to the pushforward of `𝒪_Y`. The quotient map is locally surjective on sections, so lifting sections locally proves multiplicativity of the induced map. Full faithfulness of pushforward along the closed embedding descends it to the subspace. The resulting factorization is local on stalks because its composite with the inclusion is local and the inclusion is surjective on stalks.

The separate theorem `stalkMap_surjective_of_isClosedImmersion` proves that surjectivity for any closed immersion of locally ringed spaces, using local surjectivity and the stalk comparison for the pushforward along an inducing map.

The criterion takes the closed subspace realization `D` as data, including its structure-sheaf quotient, and its factorization clause asserts existence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HP](https://stacks.math.columbia.edu/tag/01HP) | `factorsThrough_closedSubspace_iff` | factorization criterion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Schemes/ClosedImmersions/FactorizationExistence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
