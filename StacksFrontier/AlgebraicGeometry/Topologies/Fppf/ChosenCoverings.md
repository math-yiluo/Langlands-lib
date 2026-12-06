# Chosen étale covers inside the fppf system

Module `StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ChosenCoverings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a chosen big fppf site B, `BigFppfSite.etaleCovering` is the predicate on families that they are both étale covering families in the size-bounded category and selected coverings of B. The latter condition carries the index cardinality bound of B; being an étale covering family alone does not specify the chosen family's size bound. The module docstring also announces the Zariski, smooth and syntomic sub-collections, their precoverages and topologies, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03FF](https://stacks.math.columbia.edu/tag/03FF) | `etaleCovering` | étale coverings |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VII 1.2 | `etaleCovering` | Cov X: étale coverings |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/Fppf/ChosenCoverings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 1 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
