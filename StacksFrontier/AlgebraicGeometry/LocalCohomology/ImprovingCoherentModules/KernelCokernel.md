# Coherence of kernels of coherent module maps

Module `StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules on a ringed space, `SheafOfModules.isCoherent_iff` identifies the two coherence predicates `SheafOfModules.IsCoherent` and `Stacks.SheafOfModules.IsCoherent`, which have the same two fields (finite type, and finite type of kernels of maps from finite free modules over each open). The kernel of a morphism of coherent modules is coherent by the instance `SheafOfModules.kernel_isCoherent`, transporting `Stacks.SheafOfModules.isCoherent_kernel` through this equivalence. `coherentModules_eq` expresses the equality at the level of object properties, and the instance `coherentModules_isWeakSerreClass` transports the weak Serre class structure (Tag 01BY (5)), which includes closure under kernels, cokernels and extensions. The separate cokernel instance announced by the module docstring is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BY](https://stacks.math.columbia.edu/tag/01BY) | `kernel_isCoherent` | kernel_coherent |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.3.4 | `kernel_isCoherent` | Ker(u) coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomology/ImprovingCoherentModules/KernelCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.cokernel_isCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
