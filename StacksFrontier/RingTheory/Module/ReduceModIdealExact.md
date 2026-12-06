# Right exactness of reduction modulo an ideal

Module `StacksFrontier.RingTheory.Module.ReduceModIdealExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For maps `f : K →ₗ[R] L` and `g : L →ₗ[R] M` of modules over a commutative ring `R` with `Function.Exact f g` and `g` surjective, `LinearMap.reduceModIdeal_exact` proves that the induced maps `K/IK → L/IL → M/IM` are exact, for an ideal `I` of `R`. If `g(y) ∈ IM`, surjectivity gives `g(IL) = IM`; subtracting an element `z ∈ IL` with `g(z) = g(y)` gives `y − z = f(x)` by exactness, so the class of `y` is in the image. The other inclusion follows from `g ∘ f = 0`. Nothing is said about injectivity of the first reduced map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/ReduceModIdealExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
