# Proper morphisms as limits of proper finitely presented morphisms

Module `StacksFrontier.AlgebraicGeometry.Limits.ProperFinitePresentationLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper morphism `X → S` with quasi-compact quasi-separated S, `exists_isLimit_isProper_finitePresentation_isClosedImmersion` constructs a nonempty directed inverse system over S, with proper finitely presented stage morphisms, all transitions and limit projections closed immersions, and limit X over S. No surjectivity of `X → S` is required.

First embed X as a closed subscheme of a separated finitely presented S-scheme Y and approximate the immersion by finitely presented closed immersions. A proper surjective Chow modification of Y immerses in a projective space over S. After base change to that modification the limit immersion into projective space is proper and hence closed; the closed immersion descends to sufficiently late stages. Universal closedness descends along the surjective base changes, making the original stages proper on a cofinal tail. Choosing one such stage gives `exists_isClosedImmersion_isProper_finitePresentation`, the corresponding factorization through a proper finitely presented scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09ZR](https://stacks.math.columbia.edu/tag/09ZR) | `exists_isLimit_isProper_finitePresentation_isClosedImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProperFinitePresentationLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
