# The category of coherent sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Modules.Coherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings R on a topological space X, `AlgebraicGeometry.SheafOfModules.CoherentModules R` is the full subcategory of sheaves of R-modules on the objects M with `M.IsCoherent`. The class `SheafOfModules.IsCoherent` is defined in an imported file: M is of finite type, and for every open U and every finite index type I the kernel of every map from the free module on I to M|_U is of finite type. An instance records that the underlying sheaf of an object of `CoherentModules R` is coherent.

The rings are objects of `RingCat`, not necessarily commutative, and X, the rings and the modules lie in one universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BV](https://stacks.math.columbia.edu/tag/01BV) | `CoherentModules` | the category Coh |
| [01BV](https://stacks.math.columbia.edu/tag/01BV) | `SheafOfModules.IsCoherent` | the coherence predicate |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Coherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
