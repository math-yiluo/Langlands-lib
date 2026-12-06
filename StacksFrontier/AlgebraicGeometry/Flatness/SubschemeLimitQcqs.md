# Approximating an ideal sheaf by finite type ideals

Module `StacksFrontier.AlgebraicGeometry.Flatness.SubschemeLimitQcqs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-compact quasi-separated X and ideal sheaf data K, `Stacks.Flatness.le_iSup_finitePresentationSubscheme` bounds K above by the supremum of the ideals J ≤ K cutting out finitely presented closed subschemes. The reverse inequality is automatic from J ≤ K. The proof uses the supremum of finitely generated ideal sheaves below K and the criterion that the corresponding closed immersions are finitely presented.

That the closed subscheme cut out by K is the limit of its finite-presentation closed enlargements, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/SubschemeLimitQcqs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Flatness.isLimitSubschemeCone`, `Stacks.Flatness.nonempty_isLimit_subschemeCone`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
