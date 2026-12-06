# Restricting a pulled-back section

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.PullbackSectionCalculus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Y ⟶ X` be a morphism of schemes, M an `𝒪_X`-module, `a ∈ M(U)`, and `V′ ⊆ V ⊆ f⁻¹(U)` opens of Y. `Stacks.AlgebraicGeometry.ModuleLimits.pullbackSection_shrink` identifies the restriction to V′ of the pullback of a over V with its pullback directly over V′. It unfolds `stacksPullbackSection` and applies composition of restriction maps to the two inclusions. The original open U on X and section a are fixed; only the open on Y changes.

The module docstring announces criteria for morphisms out of a pullback, iterated pulled-back sections and the cocycle condition for `canHom`; the file holds none of them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/PullbackSectionCalculus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
