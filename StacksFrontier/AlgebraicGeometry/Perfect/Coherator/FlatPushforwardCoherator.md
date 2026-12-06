# Additivity of module pullback

Module `StacksFrontier.AlgebraicGeometry.Perfect.Coherator.FlatPushforwardCoherator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ Y`, `AlgebraicGeometry.pullback_additive` proves that the pullback `f^*` of all `𝒪_Y`-modules to `𝒪_X`-modules (`Scheme.Modules.pullback f`) is an additive functor. It is the left adjoint of `Scheme.Modules.pullbackPushforwardAdjunction f`, and a left adjoint between preadditive categories is additive. No flatness of `f` is needed.

The module docstring also announces left exactness of pullback for flat `f`, the compatibility of pullback and pushforward with the inclusion of quasi-coherent modules, and a re-export of the flat pushforward comparison `AlgebraicGeometry.flatPushforwardCoheratorIso`; none of these is in the file or its imports.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Coherator/FlatPushforwardCoherator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.quasicoherentPullbackCompι`, `AlgebraicGeometry.quasicoherentPushforwardCompι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
