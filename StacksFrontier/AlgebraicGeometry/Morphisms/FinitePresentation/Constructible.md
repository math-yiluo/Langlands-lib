# Inverse images and neighbourhoods of locally constructible sets

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Constructible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLocallyConstructible_preimage` shows that the inverse image of a locally constructible set under any scheme morphism is locally constructible (Tag 054I). On compatible affine opens the restricted morphism is spectral, so the pullback of a constructible set is constructible.

If E is locally constructible and contains every generalization x′ of x (written x′ ⤳ x), then `mem_nhds_of_isLocallyConstructible_of_specializes_subset` proves that E is a neighbourhood of x (Tag 05LW). On an affine open containing x the complement is constructible. The spectral-space closure criterion would give a point of that complement specializing to x if x lay in its closure, contradicting the hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054I](https://stacks.math.columbia.edu/tag/054I) | `isLocallyConstructible_preimage` | locally constructible case |
| [05LW](https://stacks.math.columbia.edu/tag/05LW) | `mem_nhds_of_isLocallyConstructible_of_specializes_subset` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.8.2 | `isLocallyConstructible_preimage` | locally constructible |
| EGA | IV 9.2.2 | `isLocallyConstructible_preimage` | Forward implication only |
| EGA | 0 9.2.5 | `mem_nhds_of_isLocallyConstructible_of_specializes_subset` | sufficiency |
| SGA | 3 XV 3.3 | `mem_nhds_of_isLocallyConstructible_of_specializes_subset` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/Constructible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
