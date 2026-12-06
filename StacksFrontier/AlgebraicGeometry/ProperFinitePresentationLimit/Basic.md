# Finite-presentation closed enlargements of a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.ProperFinitePresentationLimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion j : X → Y, `properStageDiagram` is the inverse diagram of finite-presentation closed subschemes of Y containing X, indexed by the opposite of the finite-presentation subscheme poset for `j.ker`. `properStageCone` takes the canonical maps from X to the enlargements. If Y is quasi-compact and quasi-separated, `isLimit_properStageCone` exhibits X as the limit in schemes, by carrying the limit over Y (Tag 09ZP) along the forgetful functor, which preserves cofiltered limits. Each leg is a closed immersion by `isClosedImmersion_properStageCone_app`, since its composite with the stage immersion equals j.

For p : Y → S, `properStageStructure` sends every stage to S through p. `properStageCone_comp_properStageStructure` identifies every such composite from X with j followed by p, and `finitePresentation_properStageStructure_app` proves finite presentation over S if p is of finite presentation, by composition. The limit construction needs no properness hypothesis. The module docstring also announces Tag 09ZR from its single-stage form, its locally Noetherian case and properness of the stages; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperFinitePresentationLimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isProper_finitePresentation_isLimit_of_exists_model`, `AlgebraicGeometry.exists_isProper_finitePresentation_isLimit_of_isLocallyNoetherian`, `AlgebraicGeometry.isProper_properStageStructure_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
