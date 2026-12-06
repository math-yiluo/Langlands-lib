# Sections of derived internal Hom on K-flat and K-injective models

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsFromAKFlatSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a K-flat complex A and a K-injective complex I on a ringed site, the internal Hom complex from A to I is K-injective. Thus `derivedSheafHomSectionsEquivOfKFlat` identifies degree-zero hypercohomology of the derived internal Hom over U with the additive group of derived-category maps from A restricted to U to I restricted to U. The global analogue `derivedSheafHomGlobalSectionsEquivOfKFlat` identifies global degree-zero hypercohomology with derived-category maps from A to I. These are comparisons at the stated representatives, under the sheafification and total tensor hypotheses, not the passage to arbitrary derived objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsFromAKFlatSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
