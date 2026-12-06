# Finite presentation under pullback

Module `StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationPullbackScheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme morphism f : X → Y and finitely presented 𝒪_Y-module M, `Stacks.Modules.isFinitePresentation_pullback` proves that f*M is finitely presented. The module pullback agrees with that on the underlying ringed spaces, where the finite-presentation theorem applies. No flatness of f is required. The instance form, the reflection along isomorphisms, the case of an open equal to the whole space and quasi-coherence of finitely presented modules, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationPullbackScheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Modules.instIsFinitePresentationPullbackObj`, `Stacks.Modules.isFinitePresentation_of_pullback_isIso`, `Stacks.Modules.isFinitePresentation_of_restrict_eq_top`, `Stacks.Modules.isIso_ι_of_eq_top`, `Stacks.Modules.isQuasicoherent_of_isFinitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
