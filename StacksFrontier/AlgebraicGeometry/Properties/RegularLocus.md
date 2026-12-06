# Regularity from the empty singular locus

Module `StacksFrontier.AlgebraicGeometry.Properties.RegularLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isRegular_of_singularLocus_eq_empty` proves that a locally Noetherian scheme with empty singular locus is regular. Every stalk is then a regular local ring. On an affine neighbourhood the ring of sections is Noetherian by the local Noetherian hypothesis, and all of its prime localizations are regular because they identify with stalks. Thus that affine neighbourhood has a regular ring of sections, which is `StacksIsRegular X`.

The module docstring announces an equivalence and the direction from regularity to an empty singular locus; only the direction above is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/RegularLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isRegular_iff_singularLocus_eq_empty`, `AlgebraicGeometry.singularLocus_eq_empty_of_isRegular`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
