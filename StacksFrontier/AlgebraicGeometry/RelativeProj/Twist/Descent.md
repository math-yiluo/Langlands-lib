# Descent of twist comparisons along affine base inclusions

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the relative Proj of a graded algebra sheaf and affine base opens W ⊆ W′, restriction induces a graded map of section rings A(W′) → A(W). `isAwayDegreewise_of_eq_basicOpen` treats restriction to a principal open as a degreewise localization away from the corresponding degree-zero function, and `isAwayDegreewise_restrictOfBase` gives the analogous localization from W to a principal open of W′ contained in W. `chartToBase_projInclusion` and `basicOpen_eq_chartToBase_preimage` identify the base maps and the principal opens used in the comparison.

`bijective_fibreMap_gradedSectionRestriction` proves the fiber comparison bijective at every point of the smaller chart. Choose a principal neighborhood from the larger base contained in the smaller, then use the localization comparisons for both maps to that neighborhood to cancel the further factor. `bijective_sectionsMap_gradedSectionRestriction` similarly obtains section bijectivity in each integer twist over any open of the larger chart for which every point lies in the image of the smaller chart. It descends local surjectivity along principal neighborhoods and glues by pointwise injectivity. The module docstring also announces that the twist comparison θ is an isomorphism; that statement is not in the file, which stops at the fiber and section bijections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.isIso_twistMap_gradedSectionRestriction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
