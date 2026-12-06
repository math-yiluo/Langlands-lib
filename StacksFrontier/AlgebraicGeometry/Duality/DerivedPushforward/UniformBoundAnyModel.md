# Uniform upper bound for derived direct image in any model

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.UniformBoundAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be quasi-compact and quasi-separated, with Y quasi-compact. `exists_isZero_homology_modulePushforward_of_qcqs` uses the bound in the standard derived model to show a uniform vanishing bound on the termwise direct image of any K-injective replacement s : K ⟶ I, where K has quasi-coherent cohomology and cohomology zero above b: the cohomology of f_*I vanishes in degrees ≥ b + N. `isIso_derivedPushforwardUnit_app_of_isKInjective` shows that the comparison f_* ⟶ Rf_*, `derivedPushforwardUnit`, is invertible on the K-injective complex I at any model, and `derivedPushforwardObjIso` transports from a complex along a quasi-isomorphism to this replacement.

`exists_isZero_homology_derivedPushforward_anyModel`, for arbitrary instances `HasDerivedCategory.{w}` on both sides, represents an object by a complex and applies the model-independent complex bound through the localization–homology comparison. `exists_isLE_derivedPushforward_obj_anyModel` concludes that one integer N bounds the increase in upper cohomological degree: E ∈ D^{≤ b} with quasi-coherent cohomology implies Rf_*E ∈ D^{≤ b + N}. The uniform bound concerns the morphism, not a chosen resolution or a single object.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D5](https://stacks.math.columbia.edu/tag/08D5) | `exists_isLE_derivedPushforward_obj_anyModel` | part (2), at an arbitrary derived category |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBoundAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
