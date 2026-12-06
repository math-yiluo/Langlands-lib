# An associated maximal ideal for a degree-zero dualizing module

Module `StacksFrontier.RingTheory.Dualizing.AssociatedPrimeRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring with maximal ideal `𝔪` and `N` an `A`-module whose degree-zero complex `N[0]` is a dualizing complex. `mem_associatedPrimes_self_of_mem_associatedPrimes_maximalIdeal` shows that `𝔪 ∈ Ass_A(N)` implies `𝔪 ∈ Ass_A(A)`. A shift of `N[0]` is normalized; it has cohomology in one degree, so `A` is Cohen–Macaulay and `N` is its dualizing module, hence maximal Cohen–Macaulay: `depth(N) = dim(A)`. The associated maximal ideal makes this depth zero, so `dim(A) = 0`, Cohen–Macaulayness gives `depth(A) = 0`, and that is `𝔪 ∈ Ass_A(A)`. Consequently `not_isSMulRegular_of_mem_associatedPrimes_maximalIdeal` says that no `t ∈ 𝔪` is a nonzerodivisor on `A`. Everything is stated for modules in the universe of `A` and the standard model of the derived category.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/AssociatedPrimeRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
