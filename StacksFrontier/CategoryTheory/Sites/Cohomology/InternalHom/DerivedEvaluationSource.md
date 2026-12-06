# The total tensor model for the source of derived evaluation

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedEvaluationSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, existence of all total tensor complexes and a derived category of `O`-modules), a K-flat complex `A`, a K-injective complex `C` and any complex `B`, `derivedSheafHomTensorComparison` is an isomorphism in `D(O)` between the derived tensor product `RSheafHom(QB, QC) ⊗ᴸ QA` and the class of the total tensor complex of the internal Hom complex `SheafHom(B, C)` with `A`. It first computes the derived internal Hom by the K-injective target (`derivedSheafHomComparison`), then applies the one-sided K-flat tensor comparison on the right (`comparisonRight`), which needs no flatness of the left factor. The file holds only this isomorphism, not an evaluation map or its naturality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedEvaluationSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
