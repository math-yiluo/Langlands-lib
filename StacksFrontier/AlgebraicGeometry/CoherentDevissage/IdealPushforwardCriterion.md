# The ideal-pushforward dévissage criterion

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealPushforwardCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`property_of_isCoherent` (Tag 01YG): let X be a Noetherian scheme and P a property of `𝒪_X`-modules that

- holds for the zero module `⊤_ X.Modules`;
- is stable under extensions: in a short exact sequence with three coherent terms, P of the outer terms gives P of the middle term;
- holds for `i_* I` for every closed immersion `i : Z ⟶ X` with Z integral and every quasi-coherent ideal I of `𝒪_Z`.

Then P holds for every coherent `𝒪_X`-module.

Proof: every coherent module has a filtration whose successive quotients are such direct images (`hasIdealFiltration`, Tag 01YF), and `property_of_forall_hasIdealFiltration` carries P along it.

The hypothesis on the zero module is needed: on the empty scheme there is no integral closed subscheme, so the other two hypotheses hold for the property that is always false.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YG](https://stacks.math.columbia.edu/tag/01YG) | `property_of_isCoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealPushforwardCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
