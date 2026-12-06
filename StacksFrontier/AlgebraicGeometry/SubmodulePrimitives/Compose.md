# Composing submodules of a sheaf of modules

Module `StacksFrontier.AlgebraicGeometry.SubmodulePrimitives.Compose`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site let `G ⊆ N ⊆ M` be successive submodule sheaves. `composeObj` is the sectionwise image of `G(U)` in `M(U)` along the inclusion of `N(U)`. `mem_composeObj_iff` characterizes membership by membership first in `N(U)`, then in `G(U)` when the section is read in `N(U)`. `preCompose` gives the resulting subpresheaf, and `compose` proves it is a subsheaf by applying local membership for N and then for G. Over an object `U` where `G` is everything (`G.obj U = ⊤`), `compose_obj_of_eq_top` gives `(compose N G).obj U = N.obj U`.

`composeEquiv` identifies `G(U)` linearly with its image, and these equivalences are natural in U, giving `composeIso` between the associated module sheaves. No finiteness or quasi-coherence hypothesis is used.

The module docstring also announces the membership criterion and the inclusion `compose N G ≤ N` for the whole submodule (the file has them object by object, as `mem_composeObj_iff` and `composeObj_le`), the compatibility of `composeIso` with the inclusions into `M`, and that the two inclusions define the same subobject; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmodulePrimitives/Compose.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 9 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SubmodulePrimitives.composeIso_hom_ι`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.composeIso_hom_ι_assoc`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.compose_le`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.compose_obj`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.mem_compose_iff`, `Stacks.AlgebraicGeometry.SubmodulePrimitives.subobjectMk_compose_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
