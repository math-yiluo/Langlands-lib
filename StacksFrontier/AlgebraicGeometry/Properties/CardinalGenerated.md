# A cardinal bound on local module generators

Module `StacksFrontier.AlgebraicGeometry.Properties.CardinalGenerated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a site and a sheaf of `R`-modules `M`, `IsCardinalGenerated` asks for local generator data `σ` such that on every member `i` of its covering family, the indexing type of the chosen generators has cardinal at most `κ`. The definition uses weak sheafification on each over-site for abelian presheaves and assumes its equivalences are the locally bijective maps. The bound is uniform across the chosen local family; it is not a bound on a set of global sections or on the size of the cover.

The module docstring also announces the characterization by open covers on a topological space, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [077L](https://stacks.math.columbia.edu/tag/077L) | `IsCardinalGenerated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/CardinalGenerated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.isCardinalGenerated_iff_exists_openCover_generatingSets`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
