# Multiplying a section by an ideal-power section

Module `StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.FirstDisplay`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be ideal-sheaf data on a scheme X, G an `𝒪_X`-module and n a natural number. `idealPowSmul I n G` is the subsheaf `Iⁿ G` of G (`idealPowerMultiple I n G`), viewed as an object of `X.Modules`; for G = `𝒪_X` it is the ideal power `Iⁿ`.

`smul_mem_idealPowerMultiple`: on any open V, if a ∈ Γ(X, V) is a section of the subsheaf `Iⁿ 𝒪_X` and g ∈ Γ(G, V), then a • g is a section of `Iⁿ G` over V.

Proof: membership in a subsheaf can be tested on the affine opens V′ ⊆ V. There the restriction of a lies in `I(V′)ⁿ`, and `I(V′)ⁿ • G(V′)` is contained in `(Iⁿ G)(V′)` by the defining lower bound of `Iⁿ G`. No quasi-coherence of G is needed.

The module docstring also describes the direct system `n ↦ Hom(Iⁿ G, F)`, the isomorphism `(Iⁿ G)|_U ≅ G|_U` away from the support of I, and the canonical map `colim_n Hom(Iⁿ G, F) ⟶ Hom(G|_U, F|_U)` of Tag 01YB; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/FirstDisplay.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 2 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
