# Finitely presented closed subschemes containing a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Flatness.SubschemeFiltered`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf K on X, `Stacks.Flatness.FinitePresentationSubscheme` indexes the ideals J ≤ K whose associated closed immersions are finitely presented. These cut out closed subschemes containing the one defined by K. `Stacks.Flatness.subschemeDiagram` sends the opposite of the inclusion order to schemes over X, so inclusions of ideals induce inclusions of closed subschemes in the reverse direction. `Stacks.Flatness.finitePresentationSubscheme_isFiltered` proves filteredness: the zero ideal gives a member, and the sum of two members gives an upper bound, since it is still below K and its closed immersion is finitely presented.

## To watch for

- This is only the directedness half of Tag 0EV9, proved for any K. The tag states it for the ideal of sections supported on the inverse image of the centre of an almost blowup square over a quasi-compact and quasi-separated scheme; the condition J ≤ K matches the condition of the tag by Tag 0EV8.
- The canonical cone on this system with vertex the closed subscheme cut out by K, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/SubschemeFiltered.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Flatness.subschemeCone`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
