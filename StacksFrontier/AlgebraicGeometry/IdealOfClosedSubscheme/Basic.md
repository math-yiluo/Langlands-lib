# Naturality of pullback on global sections

Module `StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of schemes and a morphism `φ : F ⟶ G` of `𝒪_Y`-modules, `Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality_app` states that the square of global section maps with horizontal pullback and vertical maps induced by `φ` and `f^*φ` commutes, where `pullbackGlobalSections f F : Γ(F, ⊤) ⟶ Γ(f^*F, ⊤)` is the pullback of global sections. The proof pastes the naturality square of the adjunction unit with the naturality square of identification of sections over the inverse image of the whole target with sections over the whole source. `pullbackGlobalSections_naturality` evaluates that identity on a section. No closed immersion, projective spectrum, or quasi-coherence hypothesis is required.

The homogeneous ideal of a closed subscheme of a projective spectrum, which the module docstring describes, and its properties are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealOfClosedSubscheme/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 3 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
