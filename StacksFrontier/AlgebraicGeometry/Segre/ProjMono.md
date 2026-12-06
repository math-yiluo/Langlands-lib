# A monomorphism into Proj from generating global sections

Module `StacksFrontier.AlgebraicGeometry.Segre.ProjMono`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒜` be an `ℕ`-grading of a ring `A` and let a surjective ring map `f : A → Γ(X, 𝒪_X)`, for `X` affine, send an element `t ∈ 𝒜 1` to 1. The chart ring map `(𝒜_t)₀ → R_{1}`, `a / tⁿ ↦ f a`, is surjective (`surjective_awayMap_algebraMap`, which needs only a surjective ring map f : A → R with f t = 1): represent a function by an element of A and divide each of its homogeneous components by the matching power of t. Its `Spec` is a closed immersion, which gives that the chart morphism `X_{f t} ⟶ D₊(t)` is a closed immersion (`isClosedImmersion_toBasicOpenOfGlobalSections`).

If the irrelevant ideal maps to the unit ideal, the global-sections construction gives a morphism `X ⟶ Proj 𝒜` (`fromOfGlobalSections`). Since `f t = 1`, `X_{f t} = X`, so this morphism is an isomorphism followed by that closed immersion and the open immersion `D₊(t) ⟶ Proj 𝒜`, hence a monomorphism (`mono_fromOfGlobalSections`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/ProjMono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
