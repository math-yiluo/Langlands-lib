# Finite type under pullback

Module `StacksFrontier.AlgebraicGeometry.Modules.FiniteTypePullbackScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an arbitrary morphism f : X → Y and finite-type 𝒪_Y-module M, `Stacks.Modules.isFiniteType_pullback` gives finite type of f*M by applying the module-pullback preservation theorem on the underlying ringed spaces. No quasi-coherence or flatness is required. The instance form that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FiniteTypePullbackScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Modules.instIsFiniteTypePullbackObj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
