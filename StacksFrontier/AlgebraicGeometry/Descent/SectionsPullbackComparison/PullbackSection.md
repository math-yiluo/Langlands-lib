# Pullback of sections and compatibility with restriction

Module `StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.PullbackSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : Y ⟶ X`, an 𝒪_X-module M, and opens `U ⊆ X` and `V ⊆ f⁻¹U`, `pullbackSectionHom` sends `Γ(U, M)` additively to `Γ(V, f^*M)`. It takes the unit of `f^* ⊣ f_*` on U, then restricts to V. `pullbackSectionHom_apply` identifies its value with `Scheme.Modules.stacksPullbackSection`.

`pullbackSectionHom_smul` gives semilinearity over `f.appLE U V h : Γ(X, U) → Γ(Y, V)`. `pullbackSectionHom_map` says restricting first to `U′ ⊆ U` does not change the pullback to a fixed `V ⊆ f⁻¹U′`, by naturality of the unit and composition of restrictions. No affineness or flatness of f is required. The module docstring also announces the identification of the restriction maps of the pullback-sections presheaf with this map, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/SectionsPullbackComparison/PullbackSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pullbackSectionsMap_eq_comp`, `AlgebraicGeometry.pullbackSectionsMap_pullbackSectionHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
