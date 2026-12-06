# Relative ampleness of a twisted tensor product

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.CompositionThreshold`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Y`, `g : Y → S`, and let `L, M` be invertible modules on `X, Y`, respectively. The isomorphism `restrictTensorPullbackPowIso` identifies the restriction of `L ⊗ f^*(M^(⊗a))` over an open of S with the tensor construction for the restricted data. `RelativeEventualAffineDatum` requires `EventualAffineDatum` for the restricted data over every affine open of S. Given the datum over a fixed open and quasi-compactness of its inverse image, `exists_threshold_isAmple_preimage` gives an eventual ampleness threshold for this restriction.

If S is quasi-compact, L is f-ample, and M is g-ample, `exists_threshold_isRelativelyAmple_comp` gives a single n such that `L ⊗ f^*(M^(⊗a))` is `(g ∘ f)`-ample for all `a ≥ n`, **assuming** `RelativeEventualAffineDatum` on each affine base open. The proof takes the maximum of the local thresholds over a finite affine subcover and uses locality on the base. The affine-section datum is an input, not deduced from relative ampleness in this theorem.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C4K](https://stacks.math.columbia.edu/tag/0C4K) | `exists_threshold_isRelativelyAmple_comp` | on Tag 01PW as EventualAffineDatum over each affine open of the base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/CompositionThreshold.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
