# Openness and uniqueness of the local free rank

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The library's finite locally free condition of fixed rank is invariant under module isomorphisms and is preserved under arbitrary pullback (`invertibleRank_of_moduleIso`, `invertibleRank_pullback`). `invertibleRank_pullback_comp` passes from the pullback along b to the pullback along any a ≫ b, through the comparison isomorphism of pullbacks, and `invertibleRank_pullback_of_le` passes from an open to a smaller open.

For a module F, `isOpen_setOf_freeAtPointOfRank` shows that the points with a neighbourhood where F is finite locally free of rank p form an open: a neighbourhood that witnesses the property at one point witnesses it for every point of that neighbourhood. The theorem `freeAtPointOfRank_unique` shows that the rank at a point is determined: it restricts both witnesses to the intersection of the two neighbourhoods, which contains the point, and identifies both ranks with the fibre rank there.

The free-rank locus of the family of Situation 05MP, its image in the base and their properties, announced in the module docstring, are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 6.10 | `freeAtPointOfRank_unique` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 8 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
