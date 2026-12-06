# Blowing up an effective Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Blowup.CartierCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the ideal sheaf `I` on `X` is an effective Cartier divisor, `isIso_blowUpToBase_of_isEffectiveCartierDivisor` shows that the blowup morphism `blowUpToBase I` is an isomorphism. Then the identity of `X` lies in the category of schemes over `X` on which the inverse image of `I` is an effective Cartier divisor, and the blowup is a final object of that category (`isTerminal_blowUp`, Tag 0806). The classifying morphism `g : X ⟶ Bl_I X` over `X` composed with the blowup morphism is `𝟙 X`, because `g` lies over `X`; in the other order the composite is the identity of the blowup by uniqueness of morphisms into a final object.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0807](https://stacks.math.columbia.edu/tag/0807) | `isIso_blowUpToBase_of_isEffectiveCartierDivisor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/CartierCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
