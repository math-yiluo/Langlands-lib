# Extending an isomorphism from functorial resolutions

Module `StacksFrontier.CategoryTheory.Localization.ExtendFromResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Q be a localization and let a functorial resolution carry each object to one with a specified property, through a natural map inverted by Q. A comparison of two functors on the localization, given by isomorphisms at images of objects with the property and natural on their source morphisms, extends to a natural isomorphism everywhere. Conjugate the comparison at the resolution by the inverted resolution maps and use naturality of the resolution. The resulting isomorphism after precomposing with Q descends by fully faithful restriction along the localization. `CategoryTheory.exists_natIso_of_isoOnResolutions` asserts the existence of an isomorphism `F ≅ G` whose component at `Q.obj c` is the given one for every c with the property. The module docstring also announces that the isomorphism is uniquely determined by these components; that uniqueness statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/ExtendFromResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.natTrans_ext_of_resolutions`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
