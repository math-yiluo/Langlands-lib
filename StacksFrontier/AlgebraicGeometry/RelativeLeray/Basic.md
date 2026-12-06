# Acyclicity of a direct image of an injective module

Module `StacksFrontier.AlgebraicGeometry.RelativeLeray.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Direct image of module sheaves on ringed spaces preserves finite limits, being a right adjoint (`preservesFiniteLimits_modulePushforward`). For composable morphisms f and g and an injective module sheaf I on the source, `isZero_rightDerivedPlus_modulePushforward_obj_injective` proves that the positive right derived functors of g_* vanish on f_*I. The underlying sheaf of f_*I is flasque; the vanishing follows from flasque acyclicity for g_*. With left exactness this gives `rightAcyclic_modulePushforward_obj_injective`: f_*I is right acyclic for g_*, the acyclicity input of the relative Leray spectral sequence (Tag 01F6). The module docstring also announces the equality f_* ⋙ g_* = (f ≫ g)_* and flasqueness of the pushforward of a flasque module; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeLeray/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.RelativeLeray.isFlasque_modulePushforward`, `Stacks.RelativeLeray.isFlasque_of_injective`, `Stacks.RelativeLeray.modulePushforward_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
