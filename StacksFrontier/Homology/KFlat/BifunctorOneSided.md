# Computing the derived bifunctor with a K-flat right factor

Module `StacksFrontier.Homology.KFlat.BifunctorOneSided`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A ⥤ B ⥤ D` be an additive bifunctor between abelian categories whose derived descent `derivedBifunctor` exists (the two K-flat localization instances are assumed). For a K-flat right complex L, `comparisonRight` computes the derived bifunctor at the classes of K,L by the image of their ordinary total complex, without requiring K to be K-flat. Totalization with L fixed inverts quasi-isomorphisms in the left slot (`totalToDerivedRight_inverts`), so it can first descend there with the right argument still a K-flat model (`derivedToDerivedRight`). The resulting descent is identified with the bifunctor derived using two K-flat localizations (`derivedBifunctorRightIso`). The comparison is natural for cochain maps in the left slot and for maps between K-flat complexes in the right slot (`comparisonRight_naturality_left`, `comparisonRight_naturality_right`, `comparisonRight_naturality`).

Only the K-flat right factor is treated; the module docstring's remark that a left K-flat K also suffices against an arbitrary L is not proved in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorOneSided.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
