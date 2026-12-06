# Restriction of flat module sheaves to open subspaces

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatOpenRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a space X, an open U and a sheaf O of commutative rings, `AlgebraicGeometry.SheafOfModules.commRingRestrict` is the restricted ring sheaf on U. The theorem `isFlat_restrictMod` shows that the restriction of a flat sheaf of O-modules to U is flat over this sheaf.

The proof uses the criterion of flatness on stalks (`isFlat_iff_stalk_flat`). At x in U the restriction identifies the ring stalks, with `restrictCommStalkRingEquiv` and `restrictCommStalkRingEquiv_smul` comparing the two presentations of the restricted ring stalk and their actions. The restricted module stalk then identifies linearly with the original stalk over the corresponding scalar ring. The lemma `isFlat_of_ringEquiv` transports flatness along a ring isomorphism when the actions agree; for `e : R ≃+* S` it shows that S is flat over R, being isomorphic to R as an R-module, and uses transitivity of flatness. The space, ring values and module values use the same universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatOpenRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
