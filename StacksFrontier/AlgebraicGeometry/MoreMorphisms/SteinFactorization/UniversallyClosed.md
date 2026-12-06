# Integral section maps for universally closed morphisms

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.UniversallyClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a universally closed f : X → S and an affine open U ⊆ S, `isIntegral_app_of_universallyClosed` proves that the ring map Γ(S, U) → Γ(X, f⁻¹U) is integral. Restrict f over U and identify this arrow with the map on global sections of the restricted universally closed morphism to an affine target.

If f is also quasi-separated, `isIso_toNormalization_app` shows that the first map of the relative normalization factorization induces an isomorphism on sections over the inverse image of U in the normalization. In the affine description the map is the inclusion of the integral closure of Γ(S, U) in Γ(X, f⁻¹U); integrality says the closure is the entire ring.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03GQ](https://stacks.math.columbia.edu/tag/03GQ) | `isIntegral_app_of_universallyClosed` | integrality of the pushed-forward structure sheaf |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/UniversallyClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
