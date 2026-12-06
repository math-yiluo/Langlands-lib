# Pullback and its adjunction on quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.FlatPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of schemes f : X → Y, `quasicoherentPullback` restricts ordinary pullback to the quasi-coherent full subcategories, since pullback preserves quasi-coherence. If f is quasi-compact and quasi-separated, pushforward also preserves quasi-coherence and `quasicoherentPullbackPushforwardAdjunction` restricts the ambient pullback–pushforward adjunction along the fully faithful inclusions. `preservesFiniteColimits_modulesPullback` records finite-colimit preservation of ordinary pullback on all modules, from the ambient adjunction. The module docstring also announces exactness of the restricted pullback for flat f, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/FlatPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.quasicoherentPullback_additive`, `AlgebraicGeometry.quasicoherentPullback_preservesFiniteColimits`, `AlgebraicGeometry.quasicoherentPullback_preservesFiniteLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
