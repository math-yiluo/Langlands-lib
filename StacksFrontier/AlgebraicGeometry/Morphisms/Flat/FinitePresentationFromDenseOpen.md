# Finite presentation from a scheme-theoretically dense open

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FinitePresentationFromDenseOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite presentation and `F` a quasi-coherent `𝒪_X`-module of finite type, flat over `S` (`IsFlatOver`). If `U` is a retrocompact, scheme-theoretically dense open of `S` and the pullback of `F` to `f ⁻¹ᵁ U` is of finite presentation, `isFinitePresentation_of_isFlatOver_of_retrocompact_dense_open` proves that `F` is of finite presentation. The proof passes to compatible affine charts, where the dense open of the affine base admits a finite principal cover. Scheme-theoretic density provides injectivity into the family of localizations; relative flatness preserves the detection of zero after tensoring with the module. The finite presentations over the principal opens then let one choose finitely many relations for the affine module, with the detection argument eliminating the residual kernel. Finite presentation on all such charts gives the sheaf result.

`locallyOfFinitePresentation_of_flat_of_retrocompact_dense_open` treats a flat morphism `f` locally of finite type whose restriction `f ∣_ U` over such an open is locally of finite presentation, and proves that `f` is locally of finite presentation. Affine-locally, embed the source as a closed subscheme of a finitely presented scheme over the base. The direct image of its structure module has finite type, is flat over the base, and is finitely presented over the dense open; the module result makes it finitely presented globally on the chart. This gives a finitely generated defining ideal and hence a finitely presented closed immersion, proving the assertion for `f`. Topological density alone is not the hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [081N](https://stacks.math.columbia.edu/tag/081N) | `isFinitePresentation_of_isFlatOver_of_retrocompact_dense_open` |  |
| [081P](https://stacks.math.columbia.edu/tag/081P) | `locallyOfFinitePresentation_of_flat_of_retrocompact_dense_open` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FinitePresentationFromDenseOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
