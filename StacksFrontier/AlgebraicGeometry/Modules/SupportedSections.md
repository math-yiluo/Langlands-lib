# The subsheaf of sections supported in a subset

Module `StacksFrontier.AlgebraicGeometry.Modules.SupportedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an 𝒪_X-module F and any subset Z ⊆ X, `supportedSectionsSubmodule` assigns on an open U the sections s ∈ F(U) with s_x = 0 for every x ∈ U \ Z. `mem_supportedSectionsSubmodule_iff` states this germ test. Linearity of germ maps gives closure under the module operations, compatibility of germs with restriction gives the subpresheaf, and a section that satisfies the condition locally on a covering satisfies it. The subset need not be closed. The identification with the supported-sections subgroup of Tag 01AY that the module docstring announces is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [084L](https://stacks.math.columbia.edu/tag/084L) | `supportedSectionsSubmodule` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SupportedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_iff_mem_supportedSections`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
