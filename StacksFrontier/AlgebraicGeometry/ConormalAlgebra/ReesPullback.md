# Scalar compatibility for pulled-back sections

Module `StacksFrontier.AlgebraicGeometry.ConormalAlgebra.ReesPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `g : Z ⟶ X`, an `𝒪_X`-module M, an open `U ⊆ X`, and sections `r ∈ 𝒪_X(U)`, `a ∈ M(U)`, `Stacks.Conormal.pullbackSection_smul` says
`g^*(ra) = g♯(r) · g^*(a)` in `(g^*M)(g⁻¹U)`.
The formula requires neither affineness of U nor any property of g.

On the entire preimage the section pullback is the unit of `g^* ⊣ g_*`. This unit is linear when scalars on the direct image act through `g♯ = g.app U`.

The module docstring describes the pullback of the Rees algebra of an ideal sheaf chart by chart; none of those constructions or results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ConormalAlgebra/ReesPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 1 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
