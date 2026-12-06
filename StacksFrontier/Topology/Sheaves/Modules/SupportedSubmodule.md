# The submodule of sections supported on a subset

Module `StacksFrontier.Topology.Sheaves.Modules.SupportedSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, R a sheaf of rings on X (valued in `RingCat`, so not necessarily commutative), F a sheaf of R-modules in Mathlib's `SheafOfModules R`, and Z any subset of X. `AlgebraicGeometry.SheafOfModules.supportedSectionsSubmodule Z F` is the sub-sheaf of modules of F, as a Mathlib `F.Submodule`, whose sections over an open U are the s ∈ F(U) with germ s_x = 0 at every x ∈ U outside Z.

Zero, sums and scalar multiples have zero germs where the given sections do, restriction preserves the condition because germs commute with restriction, and the condition is local, which is the sheaf condition the structure asks for.

No hypothesis is put on Z or F, and the file proves no quasi-coherence; the module docstring places that, for Z closed with retrocompact complement and F quasi-coherent, under Tag 07ZP. The module docstring also lists two membership lemmas, one relating the condition to the supported-sections subgroup of Tag 01AY, that the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [084L](https://stacks.math.columbia.edu/tag/084L) | `supportedSectionsSubmodule` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/SupportedSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.mem_supportedSectionsSubmodule_iff`, `AlgebraicGeometry.SheafOfModules.mem_supportedSectionsSubmodule_iff_map_eq_zero`, `AlgebraicGeometry.SheafOfModules.mem_supportedSectionsSubmodule_iff_mem_supportedSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
