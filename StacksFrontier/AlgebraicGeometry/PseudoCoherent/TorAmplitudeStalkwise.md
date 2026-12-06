# Detecting zero module sheaves on stalks

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.TorAmplitudeStalkwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings on a topological space, `isZero_iff_forall_isZero_stalkFunctor_obj` shows that a sheaf of modules is zero exactly when every stalk is zero. The forward implication uses additivity of the stalk functors. The converse applies stalkwise detection of zero to the underlying sheaf of abelian groups and uses faithfulness of forgetting the module structure. This is the vanishing case of Stacks 01AG. The module docstring announces a stalkwise criterion for Tor amplitude (Stacks 09U9) and related results that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/TorAmplitudeStalkwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.hasTorAmplitudeIn_iff_forall_stalk`, `AlgebraicGeometry.SheafOfModules.isZero_homology_iff_forall_stalk`, `AlgebraicGeometry.SheafOfModules.stalkFunctor_essSurj`, `CategoryTheory.DerivedCategory.HasTorAmplitudeIn`, `CategoryTheory.DerivedCategory.hasTorAmplitudeIn_iff_hasTorAmplitude`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
