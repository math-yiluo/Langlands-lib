# Zeroth right derived direct image

Module `StacksFrontier.AlgebraicGeometry.DerivedPushforward.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → Y of schemes, `pushforwardRightDerivedZeroIso` identifies the zeroth right derived functor of direct image on module sheaves, in Mathlib's ℕ-indexed `Functor.rightDerived`, with direct image itself. It is the comparison for a left exact functor. `pushforwardRightDerivedZeroObjIso` evaluates the natural isomorphism at a module F. No conclusion about higher degrees is asserted here. The statements on quasi-coherence and finite type of R⁰f_*F, and the stability of finite type under isomorphism, that the module docstring lists are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedPushforward/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.DerivedPushforward.isFiniteType_iff_of_iso`, `Stacks.AlgebraicGeometry.DerivedPushforward.isFiniteType_of_iso`, `Stacks.AlgebraicGeometry.DerivedPushforward.isFiniteType_rightDerived_zero_iff`, `Stacks.AlgebraicGeometry.DerivedPushforward.isQuasicoherent_rightDerived_zero_iff`, `Stacks.AlgebraicGeometry.DerivedPushforward.isQuasicoherent_rightDerived_zero_of_isAffineHom`, `Stacks.AlgebraicGeometry.DerivedPushforward.localGeneratorsDataOfIso`, `Stacks.AlgebraicGeometry.DerivedPushforward.localGeneratorsDataOfIso_isFiniteType`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
