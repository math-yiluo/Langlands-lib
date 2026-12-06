# Relative flatness and affine pushforward

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.AffinePushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y` affine, `g : Y ⟶ S` and `F` a quasi-coherent module on `X`, `isFlatOver_pushforward_iff` proves that `F` is flat over `S` along `f ≫ g` if and only if `f_* F` is flat over `S` along `g`. The test on sections over affine source and base opens agrees for an affine open `W` of `Y` and its inverse image `f ⁻¹ᵁ W`, which is affine and has exactly the sections defining `f_* F`, with the same `Γ(S, V)`-module structure. Taking inverse images of the affine covers in the flatness criterion proves the reverse implication. The morphism `f` need not be flat.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FLM](https://stacks.math.columbia.edu/tag/0FLM) | `isFlatOver_pushforward_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/AffinePushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
