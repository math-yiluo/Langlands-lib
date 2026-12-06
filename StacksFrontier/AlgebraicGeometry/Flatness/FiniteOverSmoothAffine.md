# A finite map to a smooth affine neighbourhood

Module `StacksFrontier.AlgebraicGeometry.Flatness.FiniteOverSmoothAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S locally of finite type and x ∈ X, `exists_finite_over_smooth_affine` produces elementary affine étale neighbourhoods U of x and V of f(x) and a factorization U → Y → V, of π : U → Y and h : Y → V, over S, with Y affine. The map π is finite; h is smooth of relative dimension the local dimension of the original fibre at x, and all its fibres are geometrically integral. The fibre of π through the distinguished point of U is a singleton on points and the residue field extension for h at its image is purely transcendental. If f is locally of finite presentation, π is of finite presentation.

The proof starts from the finite-over-smooth factorization, shrinks the base and smooth scheme to suitable affine neighbourhoods, and takes the finite preimage to keep the source affine. Smoothness and finiteness persist under the restrictions; `geometricallyIntegral_resLE_ι_comp` maintains geometric integrality on the restricted fibres, and `purelyTranscendental_residueField_of_isOpenImmersion` carries the residue-field property across the open immersions. The conclusion concerns a factorization of the elementary neighbourhood, not of f globally.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [057L](https://stacks.math.columbia.edu/tag/057L) | `exists_finite_over_smooth_affine` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FiniteOverSmoothAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
