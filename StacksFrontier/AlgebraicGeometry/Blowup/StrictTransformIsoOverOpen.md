# Strict transform of an isomorphism over an open

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformIsoOverOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S and ideal sheaf data I on S, assume that f restricts to an isomorphism over an open U disjoint from the support of I. Then `isIso_strictTransformToBlowUp_morphismRestrict` shows that the strict-transform morphism restricts to an isomorphism over the inverse image of U in the blowup. That inverse image avoids the exceptional divisor (`preimage_le_compl_support_exceptionalIdeal`), so there the strict-transform inclusion into the fibre product is an isomorphism; the projection of the fibre product is one as well, being a base change of f over U (`isIso_pullbackSnd_morphismRestrict`, stated for any base change).

The strict-transform morphism is the closed immersion into the fibre product followed by the base change of f. This passes separatedness, local finite type, quasi-compactness and quasi-separatedness from f to the strict-transform morphism, in the lemmas `isSeparated_strictTransformToBlowUp`, `locallyOfFiniteType_strictTransformToBlowUp`, `quasiCompact_strictTransformToBlowUp` and `quasiSeparated_strictTransformToBlowUp`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformIsoOverOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
