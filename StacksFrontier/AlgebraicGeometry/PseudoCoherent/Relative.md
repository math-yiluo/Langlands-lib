# Relative pseudo-coherence of complexes and modules

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.Relative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be a locally finite-type morphism of schemes. `IsPseudoCoherentFrom` defines relative m-pseudo-coherence of a derived object by asking for some affine open cover of the base and, for each member, some affine open cover of its preimage in the source. Each source open is to admit a closed immersion into some affine space over the base open, through which the restriction of f factors. The restriction of the complex must become m-pseudo-coherent after derived pushforward along that closed immersion.

`IsPseudoCoherent` requires the condition for every integer m. For a module sheaf, `IsModulePseudoCoherentFrom` and `IsModulePseudoCoherent` apply these definitions to its complex concentrated in degree zero. The derived categories are those of `HasDerivedCategory.standard`, which the file makes a local instance only.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09UI](https://stacks.math.columbia.edu/tag/09UI) | `IsPseudoCoherentFrom` | part (1) |
| [09UI](https://stacks.math.columbia.edu/tag/09UI) | `IsPseudoCoherent` | part (2) |
| [09UI](https://stacks.math.columbia.edu/tag/09UI) | `IsModulePseudoCoherentFrom` | part (3) |
| [09UI](https://stacks.math.columbia.edu/tag/09UI) | `IsModulePseudoCoherent` | part (4) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/Relative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
