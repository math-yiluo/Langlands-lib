# Functions on the stalk base change and its infinitesimal neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.InfinitesimalBaseIdealSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → Y` and `y ∈ Y`, put `X′ = X ×_Y Spec 𝒪_{Y,y}`. `top_le_preimage_stalkBaseChangeι` shows that `X′` lies over every neighbourhood `U` of `y` because the points of the stalk spectrum map to generalizations of `y`. `pullbackToStalkBaseChange` pulls functions on `f⁻¹U` back to all of `X′`. Its compatibility with neighbourhood restriction gives `stalkBaseChangeRestrictCocone` and hence `stalkBaseChangeRestrictHom` from `(f_* 𝒪_X)_y` to `Γ(X′, 𝒪_{X′})`. The map has the expected formula on germs and commutes with the base-stalk structure maps (`stalkBaseChangeRestrictHom_toPushforwardStalk`).

`infinitesimalRestrict_eq` factors restriction of functions to `Xₙ` through `X′` by composition of section maps. The equality on germs gives `infinitesimalStalkRestrictHom_eq`. `subschemeι_appTop_eq` and `appTop_infinitesimalTransition_eq` identify the restriction and transition maps with those of the subscheme tower defined by the powers of `𝔪_y·𝒪_{X′}`. These comparisons do not assert that the stalk-to-section map is an isomorphism. The statement that the identification of `Xₙ` with the ideal-power subscheme is an isomorphism on global functions, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalBaseIdealSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FormalFunctions.isIso_appTop_infinitesimalNeighbourhoodIsoSubscheme`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
