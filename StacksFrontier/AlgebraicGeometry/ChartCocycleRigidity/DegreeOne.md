# Agreement of twist comparisons on homogeneous sections

Module `StacksFrontier.AlgebraicGeometry.ChartCocycleRigidity.DegreeOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a chain of affine opens `W ⊆ W′ ⊆ U` of the base of a relative Proj, an element of degree `k` over `U` yields global sections of the degree-`k` twists over the three charts by restriction (`resDegreeSection`). The Tag 01NO chart comparisons carry the restricted global section to the global section of the restricted element (`restrictTwistIso_resDegreeSection`), and the two readings of iterated restriction agree (`legPairIso_resDegreeSection`).

The three chart comparisons define an endomorphism of the twist over the smallest chart: invert the direct comparison and then follow the two comparisons through the middle chart. This endomorphism fixes the indicated global sections for every natural degree `k` (`legEndoChart_val_app_top`). The argument uses compatibility of the restriction isomorphism with iterated restrictions and naturality of the middle comparison. Fixing these particular sections is the result here; identity of the endomorphism on the entire twist is a separate rigidity step.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
