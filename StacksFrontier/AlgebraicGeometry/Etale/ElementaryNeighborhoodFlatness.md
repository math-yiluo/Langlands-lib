# Finite presentation and flatness after elementary étale localization

Module `StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhoodFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S be locally of finite presentation, F a quasi-coherent 𝒪_X-module of finite type, and x a point at which F is flat over S. `existsElementaryEtaleNeighborhoodFinitePresentationFlatOver` (Tag 05I5) gives an elementary étale neighbourhood (U, u) of (S, f(x)) and an open V of X ×_S Spec 𝒪_{U,u} with a point v such that v is the only point of the fibre product over x and the pullback of F to V is of finite presentation and flat over Spec 𝒪_{U,u}.

## Main results

- `ExistsElementaryEtaleNeighborhoodFinitePresentationFlatOver` names this statement, for all schemes of one universe, as a proposition; `ExistsElementaryEtaleNeighborhoodFinitePresentationFlatOverOfMem` is the weaker form in which V only contains some point over x.
- `exists_elementaryEtaleNeighborhood_isFinitePresentation_isFlatOver_of_mem` upgrades the weaker conclusion to the stronger one with no hypothesis on f or F: over an elementary neighbourhood the fibre over x is a singleton. `ExistsElementaryEtaleNeighborhoodFinitePresentationFlatOver.of_mem` is the same upgrade between the two propositions.
- `existsElementaryEtaleNeighborhoodFinitePresentationFlatOverOfMem` proves the weaker form, and the tagged theorem follows from it.
- `locallyOfFinitePresentation_of_etaleSquare`: in a commutative square whose horizontal arrows are étale, the arrow above a morphism locally of finite presentation is locally of finite presentation.
- `exists_open_isFinitePresentation_isFlatOver_of_etale`: if the pullback of a quasi-coherent F along an étale e : Y ⟶ X is of finite presentation and flat over S, so is the restriction of F to the open image of e.
- `exists_open_of_etale_stalk_pullback`: for étale neighbourhoods U of (X, x) and V of (S, f(x)) and h : U ⟶ V over f, finite presentation and flatness of the pullback of F to U ×_V Spec 𝒪_{V,v} descend to an open of X ×_S Spec 𝒪_{V,v} containing a point over x.

The pointwise form is proved by taking, from Tag 05HR, elementary étale neighbourhoods U of (X, x) and V of (S, f(x)) with h : U ⟶ V over f such that the pullback of F to U has a complete dévissage at the distinguished point. The flatness hypothesis is moved to that pullback along h, the dévissage is base changed to Spec 𝒪_{V,v}, where the imported dévissage results give finite presentation and flatness, and `exists_open_of_etale_stalk_pullback` brings the conclusion down to X ×_S Spec 𝒪_{V,v}.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05I5](https://stacks.math.columbia.edu/tag/05I5) | `existsElementaryEtaleNeighborhoodFinitePresentationFlatOver` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhoodFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
