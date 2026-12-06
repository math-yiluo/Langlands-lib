# Sections of powers of an ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.Injectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the namespace `Stacks.AlgebraicGeometry.IdealPowerColimit`, for a scheme X:

- `structureModule X` is `𝒪_X` as a sheaf of modules over itself, and the local instance `instIsQuasicoherentStructureModule` records that it is quasi-coherent.
- `subMod N` is a subsheaf N of a module M, viewed as an object of `X.Modules`.
- `app_naturality`: a morphism of sheaves of modules commutes with restriction of sections.
- For ideal-sheaf data I and n ∈ ℕ, `idealPow I n` is `Iⁿ`, the subsheaf `I ^ n • 𝒪_X` of `𝒪_X`.
- `obj_idealPow_affineOpen`: over an affine open V the sections of `Iⁿ` are the ideal `I(V)ⁿ` of Γ(X, V). This follows from the affine formula `I(V)ⁿ • ⊤` for `I ^ n • 𝒪_X` and `I(V)ⁿ · (1) = I(V)ⁿ`.

The module docstring announces the canonical map `colim_n Hom(Iⁿ, F) ⟶ Γ(U, F)` for U the complement of the support of I, and its injectivity (the first assertion of Tag 01PQ, via the affine case Tag 01PM). Neither the map nor any of these results is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/Injectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 6 are kept. The 35 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
