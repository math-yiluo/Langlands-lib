# Internal Hom of termwise split source sequences

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.InternalHomTermwiseSplit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

With target fixed, internal Hom of cochain complexes takes a short complex split in every degree to a degreewise split short complex with arrows reversed (`internalHomShortComplex`). The product description of an internal Hom term (`homDegreeIsLimit`) lets any family of maps in the source degrees induce a map of those terms (`homDegreeFamilyMap`), even when the family does not commute with the differentials. Applying this contravariant operation to the splitting maps yields `internalHomTermwiseSplitting`; the composition and additivity identities give the splitting equations. The splittings need not themselves be cochain maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/InternalHomTermwiseSplit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
