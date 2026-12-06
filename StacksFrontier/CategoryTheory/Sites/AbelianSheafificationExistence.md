# Abelian sheafification on an essentially small site

Module `StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A site whose underlying category is essentially small in the coefficient universe admits sheafification (`HasSheafify`, which includes left exactness) for presheaves valued in abelian groups of that universe: `GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall`. No inequality between the coefficient universe and the universes of the site is assumed. One transports the topology and sheafification across an equivalence with a small category, using sheafification on the small site.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/AbelianSheafificationExistence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
