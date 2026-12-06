# Size-bounded schemes and their étale covering families

Module `StacksFrontier.AlgebraicGeometry.Topologies.Etale`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a cardinal cutoff κ, `SchemeBelow` is the full subcategory of schemes with cardinal size less than κ (cut out by `schemeSizeBelow`), and `schemeBelowInclusion` is its canonical inclusion into all schemes. `IsEtaleCovering` says that a covering family in this bounded category is one whose image under that inclusion belongs to the étale precoverage of schemes. These are definitions used in constructing a big étale site. The module docstring also announces the big étale sites themselves, their topologies and results about them, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 6.3 | `AlgebraicGeometry.Scheme.etaleTopology` |  |
| SGA | 4 VII 1.2 | `AlgebraicGeometry.Scheme.etaleTopology` |  |
| SGA | 4 VII 1.3 | `AlgebraicGeometry.Scheme.etaleTopology` |  |
| SGA | 4 XVII 0.10 | `AlgebraicGeometry.Scheme.etaleTopology` | étale topology on Sch |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 4 are kept. The 67 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
