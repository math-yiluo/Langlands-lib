# Universal injectivity and flatness across module universes

Module `StacksFrontier.RingTheory.Flat.CompleteDevissageUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local ring `R` with maximal ideal `𝔪`, a projective `R`-module `M`, a flat `R`-module `N` (in independent universes) and `f : M → N`, `Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal'` shows that `f ⊗ Q` is injective for every test module `Q` in the joint universe if `M/𝔪M → N/𝔪N` is injective. `Module.Flat.rTensor_injective_of_projective_of_mem_maximalIdeal_smul_top'` takes the equivalent hypothesis that `f x ∈ 𝔪N` forces `x ∈ 𝔪M`. The proof lifts both modules to the joint universe with `ULift`, applies the single-universe form, and transports back. `Module.injective_of_rTensor_injective` gets ordinary injectivity by taking the test module to be a lift of `R`.

For any commutative `R`, `Module.flat_of_middle_flat_of_rTensor_injective` proves flatness of `M₁` and `M₃` from flatness of `M₂`, exactness of `M₁ → M₂ → M₃` with the second arrow surjective, and injectivity of `f ⊗ Q` for the first arrow `f` and every test module `Q` in the joint universe. The proof replays the diagram chase of Tag 058P with the flatness criterion `Module.Flat.iff_lTensor_preserves_injective_linearMap'`, whose test modules may lie in a larger universe. See [Stacks 05FQ](https://stacks.math.columbia.edu/tag/05FQ) and [058P](https://stacks.math.columbia.edu/tag/058P).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/CompleteDevissageUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
