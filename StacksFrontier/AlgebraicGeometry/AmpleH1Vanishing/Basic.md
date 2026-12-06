# Tensor symmetry and the ideal sequence of a closed immersion

Module `StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`tensorLeftIsoRight` is the natural isomorphism between left and right tensoring with a fixed sheaf of modules on a scheme. It does not require that the fixed module be invertible.

For a closed immersion `i : Z ⟶ X`, `shortExact_idealSheaf` gives the short exact sequence `0 → ℐ → 𝒪_X → i_*𝒪_Z → 0`. The sheaf `ℐ` is the kernel of the displayed map of structure sheaves, so the proof uses the kernel sequence together with the epimorphism of structure sheaves for a closed immersion.

For a scheme morphism `i`, assuming the stated right-adjoint and finality instances, `unit_app_unit_comp` expresses the structure-sheaf map as the adjunction unit of module pullback and pushforward at the unit module followed by the pushforward of the canonical pullback-to-unit map. No ampleness assumption or cohomology vanishing is used in these results.

The module docstring announces the tensored sequence and the surjectivity of `Γ(X, 𝓛) ⟶ Γ(Z, i^*𝓛)` when `H¹(X, ℐ ⊗ 𝓛) = 0`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 3 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
