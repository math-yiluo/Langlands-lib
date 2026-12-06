# Monotonicity of topology restriction to a slice

Module `StacksFrontier.AlgebraicGeometry.Spaces.ProetaleComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.GrothendieckTopology.over_mono`: if J and K are Grothendieck topologies on a category and J ≤ K, then J.over X ≤ K.over X for each object X. The covering condition on the slice is tested on the underlying sieve, so the original inclusion of the covering sieves proves the slice inclusion.

The module docstring announces the étale and pro-étale site comparison functors, their continuity, and sheafification and enough-injectives instances; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/ProetaleComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 1 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
