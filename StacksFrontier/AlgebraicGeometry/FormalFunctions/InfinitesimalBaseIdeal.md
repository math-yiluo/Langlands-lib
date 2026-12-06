# Infinitesimal fibres as ideal-power subschemes

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.InfinitesimalBaseIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any `f : X → Y` and `y ∈ Y`, put `X′ = X ×_Y Spec 𝒪_{Y,y}` (`stalkBaseChange`) and `ℐ = 𝔪_y·𝒪_{X′}` (`infinitesimalBaseIdealSheaf`). The isomorphism `infinitesimalNeighbourhoodIsoSubscheme` identifies `V(ℐⁿ)` with `Xₙ = X ×_Y Spec(𝒪_{Y,y}/𝔪_yⁿ)` for every `n`. It is obtained by pasting pullbacks and identifying the extension of `𝔪_yⁿ` with `ℐⁿ`.

The map `infinitesimalιBaseChange : Xₙ → X′` is a closed immersion and the isomorphism respects that inclusion by `infinitesimalNeighbourhoodIsoSubscheme_hom_comp_ιBaseChange`. For `n ≤ m`, `infinitesimalNeighbourhoodIsoSubscheme_hom_comp_transition` identifies `Xₙ → Xₘ` with the inclusion induced by `ℐᵐ ⊆ ℐⁿ`; equality can be tested after composing into `X′`, since `Xₘ → X′` is monic. No properness hypothesis is used.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalBaseIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
