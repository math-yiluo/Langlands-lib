# Vanishing consequences of the long exact cohomology sequence

Module `StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.LongExactSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`cohomologyDeltaFunctor X U` is the right derived δ-functor of `Γ(U, -)` on `𝒪_X`-modules over an open `U` of a scheme `X`; its parts in positive degree are `Hgroup` by definition, and its degree-zero part is compared with `Γ(U, -)` through `isCohomologyDeltaFunctor_rightDerived`.

For a short exact sequence `0 → ℱ₁ → ℱ₂ → ℱ₃ → 0` of `𝒪_X`-modules with `g : ℱ₂ → ℱ₃`, `epi_secF_map_g_of_isZero_hgroup_one` shows that `Γ(U, g)` is an epimorphism when `H¹(U, ℱ₁) = 0`: the connecting map into `H¹(U, ℱ₁)` is zero, so exactness at `R⁰Γ(U, ℱ₃)` gives the epimorphism, transported to `Γ(U, -)` by the degree-zero comparison. `surjective_app_of_isZero_hgroup_one` reads it as surjectivity on sections.

In any degree `n`, `isZero_hgroup_of_shortExact` shows that `Hⁿ(U, ℱ₁) = 0` and `Hⁿ(U, ℱ₃) = 0` force `Hⁿ(U, ℱ₂) = 0`, by exactness at the middle term. No quasi-coherence or affineness is assumed.

The module docstring also mentions an `example` at the end of the file re-deriving `Stacks.SectionEpiAffine.epi_secF_map_of_isAffineOpen`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/LongExactSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
