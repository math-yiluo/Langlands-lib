# Pushforward on quasi-coherent module categories

Module `StacksFrontier.AlgebraicGeometry.Perfect.Coherator.QuasiCoherentPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated morphism of schemes `f : X ⟶ Y`, `AlgebraicGeometry.quasicoherentPushforward f : Scheme.QuasicoherentModules X ⥤ Scheme.QuasicoherentModules Y` restricts the pushforward of `𝒪_X`-modules to the full subcategories of quasi-coherent modules. The construction uses quasi-coherence of `f_* M` for quasi-coherent `M` (`pushforward_isQuasicoherent`). The instance `AlgebraicGeometry.quasicoherentPushforward_additive` follows from additivity of ordinary pushforward, since equality of maps is detected by the faithful inclusion of the full subcategory. The functor is not a derived functor. The module docstring also announces the coherator, the right adjoint of the inclusion of quasi-coherent modules, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/Coherator/QuasiCoherentPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.coherator`, `AlgebraicGeometry.coherator_additive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
