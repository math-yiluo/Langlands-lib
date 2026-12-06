# Twisting sheaves on the blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowupTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf I on X, `blowUpTwist I n` is the degree-n twisting sheaf on the relative Proj of its Rees algebra, for any integer n. `isInvertibleModule_blowUpTwist` proves invertibility for every n, without finite type of I, using the transition identification of the relative Proj twist. If I has finite type, `isRelativelyAmple_blowUpTwist` proves that the degree-one twist is relatively ample for the blowup morphism. The finite-type hypothesis is used for relative ampleness, not for invertibility. The module docstring also lists the restriction of the twist to a chart and the combination of the two results as part (2) of Tag 02NS; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/BlowupTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.blowUpTwistChartIso`, `AlgebraicGeometry.exists_isInvertibleModule_isRelativelyAmple_blowUpTwist`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
