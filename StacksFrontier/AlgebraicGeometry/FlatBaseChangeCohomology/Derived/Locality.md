# Locality on the base of derived flat base change

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_schemeBaseChange_restrictSquare` gives invertibility for the comparison of restriction squares along open immersions. `schemeModuleBaseChange_pasteBase` expresses the ordinary comparison for a pasted square as the composite of the two comparisons via `pullbackCompIso`. The derived pasting comparison transports this equality to bounded-below derived categories. `isIso_schemeBaseChange_congr` allows replacement of horizontal maps by equal maps, and `pullbackSingleIso` compares flat derived pullback of a degree-zero module with the pullback module in degree zero.

For a flat cartesian base-change square, `isIso_schemeBaseChange_of_cover_base` tests the derived comparison on a cover of the original base. Pull back this cover to the new base. On each member, paste the two restriction squares with the local base-change square, cancelling the invertible comparisons for open restriction. `isIso_of_isIso_pullback_cover` then detects invertibility from these restrictions by cohomology. The local base-change isomorphisms at the restricted module are hypotheses of the criterion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
