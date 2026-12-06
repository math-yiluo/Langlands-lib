# Colimits of affine direct images with pushforward-ring scalars

Module `StacksFrontier.AlgebraicGeometry.PushforwardColimits.Free`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be affine. `preservesColimit_pushforwardModules` shows that pushforward to modules over the sheaf of rings `f_* 𝒪_X` preserves colimits of objectwise quasi-coherent diagrams, under existence of the relevant colimits of the diagram's shape. The ordinary `𝒪_S`-module pushforward is the composite with restriction of scalars along `𝒪_S → f_* 𝒪_X` and preserves such colimits. Restriction of scalars reflects the colimit of the pushed-forward diagram, giving the result before forgetting the extra action. The target is modules over `f_* 𝒪_X`, not merely `𝒪_S`-modules. The module docstring and its title also announce that free modules go to free modules, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Free.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PushforwardColimits.preservesColimit_pushforwardModules_unit`, `Stacks.AlgebraicGeometry.PushforwardColimits.pushforwardModulesFreeIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
