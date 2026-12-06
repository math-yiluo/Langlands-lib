# Ext from the structure sheaf and sheaf cohomology

Module `StacksFrontier.AlgebraicGeometry.Cohomology.ExtFromStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, a sheaf of modules `F : X.Modules` and `i : ℕ`, `derivedHomStructureSheafEquivCohomology` is an additive equivalence between `zExt (SheafOfModules.unit X.ringCatSheaf) F i`, the group of morphisms `𝒪_X ⟶ F⟦i⟧` in the derived category (with the standard derived category and `HasExt` model), and the `i`-th right derived functor of global sections evaluated at `F`. It is the comparison `SpaceModules.derivedHomEquivModuleCohomology` at `X.ringCatSheaf`.

For a scheme with a morphism `f : X ⟶ Spec k` to a field `k`, `derivedHomStructureSheafEquivCohomologyOverField` gives the same equivalence with target `cohomologyOverField k f F i`, the cohomology with scalars restricted to `k`. Restriction of scalars does not change the underlying group, so the definition is the first one; it is additive, not `k`-linear.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/ExtFromStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
