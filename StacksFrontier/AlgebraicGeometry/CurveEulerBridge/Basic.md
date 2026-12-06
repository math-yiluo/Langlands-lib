# Coherent sheaves on schemes proper over a field

Module `StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isLocallyNoetherian_of_isProper_over_field` obtains local Noetherianity from properness: the structure morphism is locally of finite type over the spectrum of a field. It follows that the structure sheaf is coherent, by `isCoherent_unit`. The theorem `isCoherent_of_isFiniteLocallyFreeOfRank` similarly establishes coherence of a finite locally free module of constant rank by applying the coherence criterion for finite locally free modules on a locally Noetherian scheme. No curve or dimension hypothesis is required. The module docstring also announces the degree as a difference of Euler characteristics, on the whole scheme and on each component; neither statement is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveEulerBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CurveEulerBridge.componentDegree_eq_eulerCharacteristic_sub`, `Stacks.AlgebraicGeometry.CurveEulerBridge.curveDegree_eq_eulerCharacteristic_sub`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
