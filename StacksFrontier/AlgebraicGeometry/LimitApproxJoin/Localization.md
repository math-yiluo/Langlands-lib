# Localizing global functions inside an open immersion

Module `StacksFrontier.AlgebraicGeometry.LimitApproxJoin.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLocalization_away_of_eq_basicOpen`: on a quasi-compact quasi-separated scheme X, the sections over an open V equal to the basic open of r form a localization of Γ(X, ⊤) away from r, with the algebra structure given by restriction along a chosen inclusion of V into ⊤. The proof substitutes the equality and applies Mathlib's qcqs localization lemma.

`bijective_awayMap_appTop_of_basicOpen_le_opensRange`: let j : V ⟶ Y be an open immersion with V quasi-compact and Y quasi-compact and quasi-separated, and let g be a global section of Y whose basic open lies in the image of j. Then the map of localizations away from g and from its restriction to V induced by `j.appTop` is bijective. The proof gets quasi-separatedness of V from j, identifies both localizations with the sections over the basic open of g, which j maps isomorphically, and checks injectivity and surjectivity elementwise through the naturality square of j. All schemes lie in one universe.

The file cites Stacks Project Tags 01P7 (the qcqs lemma), 01Z9 (whose localization hypothesis the second lemma supplies) and 07RN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxJoin/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
