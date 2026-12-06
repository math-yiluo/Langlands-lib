# Koszul regularity of open immersions

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.ImmersionIntoSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_eq` transfers Koszul regularity between equal morphisms equipped with immersion hypotheses, by substituting the equality. `isKoszulRegularImmersion_of_isOpenImmersion` shows that an open immersion is Koszul-regular. It is an immersion between schemes smooth over the target, hence regular, and regular immersions are Koszul-regular. The module docstring announces Stacks 069G, Koszul-regularity of any immersion of an open of a local complete intersection morphism into a smooth scheme, and describes its proof; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/ImmersionIntoSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.KoszulRegularCompSmooth`, `AlgebraicGeometry.exists_nhd_isKoszulRegularImmersion`, `AlgebraicGeometry.isKoszulRegularImmersion_of_isLocalCompleteIntersectionMorphism`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_eq`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_comp_eq_of_smooth`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_nhds`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_resLE_of_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
