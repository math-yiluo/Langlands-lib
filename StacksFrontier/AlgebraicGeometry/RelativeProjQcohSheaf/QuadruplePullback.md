# Degree-zero comparison for pulled-back Laurent powers

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.QuadruplePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism `g : T′ → T` and an invertible module sheaf L on T, the forward pullback comparison of integer tensor powers at degree zero is the comparison `g^*𝒪_T → 𝒪_T′` (`Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback_zero`). The proof takes the forward map of the degree-zero case of the comparison isomorphism of integral tensor powers. The module docstring announces the pullback of a quadruple along a morphism of test schemes and the preservation of the unit by the pulled-back ψ; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadruplePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.pullback`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.pullback_L`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.pullback_twisting_app`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.map_oneHom_comp_app_zero`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullback`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_one`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackUnitComparison_comp_pullbackOne_eqToHom`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullback_app`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison_unit`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.oneHom_laurent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
