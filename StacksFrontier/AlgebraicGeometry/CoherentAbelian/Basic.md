# Closure properties of coherent module sheaves

Module `StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X. There are two coherence predicates for sheaves of R-modules, `SheafOfModules.IsCoherent` and `Stacks.SheafOfModules.IsCoherent`, both with the same two fields (finite type, and finite type of the kernels of maps from finite free modules over opens, Tag 01BV).

- `isCoherent_of_stacksIsCoherent` and `stacksIsCoherent_of_isCoherent` give the two implications, and `isCoherent_iff_stacksIsCoherent` the equivalence.
- `coherentModules_eq`: the object property `M ↦ M.IsCoherent` equals `Stacks.SheafOfModules.coherentModules R`.

Transporting the known closure properties of `coherentModules R` along this equality gives the instances `coherentModules_containsZero`, `coherentModules_isClosedUnderIsomorphisms`, `coherentModules_isClosedUnderKernels`, `coherentModules_isClosedUnderCokernels` and `coherentModules_isClosedUnderExtensions`. From them:

- `isCoherent_kernel`, `isCoherent_cokernel` (Tag 01BY (3)): the kernel and the cokernel of a morphism of coherent modules are coherent.
- `isCoherent_X₂_of_shortExact` (Tag 01BY (4)): in a short exact sequence whose outer terms are coherent, the middle term is coherent.

The module docstring also announces that coherent modules form an abelian category with exact inclusion, and the remaining parts of Tag 01BY; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentAbelian/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 12 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CoherentAbelian.coherentModulesAbelian`, `AlgebraicGeometry.CoherentAbelian.coherentModules_inclusion_preservesFiniteColimits`, `AlgebraicGeometry.CoherentAbelian.coherentModules_inclusion_preservesFiniteLimits`, `AlgebraicGeometry.CoherentAbelian.isCoherent_X₁_of_shortExact`, `AlgebraicGeometry.CoherentAbelian.isCoherent_X₃_of_shortExact`, `AlgebraicGeometry.CoherentAbelian.isCoherent_of_mono`, `AlgebraicGeometry.CoherentAbelian.isFiniteType_kernel_of_isCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
