# Invertibility of a morphism identified with an isomorphism

Module `StacksFrontier.CategoryTheory.IsIsoOfEqIsoHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.isIso_of_eq_iso_hom`: if a morphism `f : X ⟶ Y` equals `e.hom` for an isomorphism `e : X ≅ Y`, then f is an isomorphism. The proof gives `e.inv` as the inverse and checks both identities by rewriting along the equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/IsIsoOfEqIsoHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
