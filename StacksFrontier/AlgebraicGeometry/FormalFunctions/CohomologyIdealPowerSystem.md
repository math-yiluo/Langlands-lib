# The Rees system of cohomology of ideal powers

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.CohomologyIdealPowerSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `X → Spec A`, `I ⊆ A`, and an `𝒪_X`-module `F`, write `Fₙ = (I·𝒪_X)ⁿF`. `idealPowerSmul` is multiplication by `a ∈ Iᵏ` from `Fₙ` to `Fₘ` for `m ≤ k + n`. It is obtained by factoring scalar multiplication through the target subsheaf. The multiplication identities follow after composing with its monic inclusion into `F`.

`cohomologyIdealPowerSystem` makes `Hᵖ(X, Fₙ)` into an `A`-linear Rees system over `Hᵖ(X, F)`. `cohomologyTr` and `cohomologyProj` come from inclusions `Fₙ ⊆ Fₘ ⊆ F`; `cohomologyMul` comes from multiplication from degree `n` to `k + n`. The laws follow by functoriality and `A`-linearity of derived global sections, with the `A`-action induced by the structure morphism.

For `A` Noetherian, `X → Spec A` proper, and `F` coherent, `exists_uniform_bound_cohomology` assumes Rees finiteness for all such systems and all degrees. It gives `c` such that the image of `Hᵖ(X, Fᵣ) → Hᵖ(X, F)` lies in `Iʳ⁻ᶜHᵖ(X, F)` for `r ≥ c`, and the kernels of the maps from `Hᵖ(X, Fₖ)` to `Hᵖ(X, F)` and to `Hᵖ(X, Fₘ)` agree for `k ≥ m + c`. The proof applies the abstract ideal-power bound to the Noetherian system obtained from Rees finiteness. The image bound here has target `Hᵖ(X, F)`, not `Hᵖ(X, Fₘ)` for arbitrary `m`. The full Tag 02OA, with Rees finiteness proved, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyIdealPowerSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 34 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.idealPowerSmulTop_comp_ι`, `Stacks.Cohomology.FormalFunctions.idealPowerSmul_comp_idealPowerMultipleMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
