# Relative finite presentation and finite direct image

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeFinitePresentation.FinitePushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a finite morphism π : X → Y between schemes over a base S commute with their structural maps f and g, which are locally of finite type. `isFinitelyPresentedRelative_pushforward_iff` (Tag 09T9): a quasi-coherent module on X is finitely presented relative to S exactly when its direct image under π is. On affine pieces, `finitePresentationRel_preimage_iff` compares relative finite presentation of the sections over π⁻¹U read over Γ(Y, U) and over Γ(X, π⁻¹U): the latter ring is finite over the former and both are of finite type over Γ(S, V), so `Module.finitePresentationRel_iff_of_finite` applies. From the direct image to the module, an affine cover of Y over affine opens of S is pulled back along π; from the module to the direct image, the direct image is first shown to be quasi-coherent and the criterion is checked on all affine opens U of Y over affine opens V of S.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09T9](https://stacks.math.columbia.edu/tag/09T9) | `isFinitelyPresentedRelative_pushforward_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeFinitePresentation/FinitePushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
