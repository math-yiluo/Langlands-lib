# Acyclic complexes vanish after derived restriction

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.Vanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All results hold at any models `HasDerivedCategory.{w}` of the derived categories involved. `CategoryTheory.DerivedCategory.isZero_Q_obj_of_acyclic` sends an acyclic cochain complex to a zero object in the derived category, since its map to the zero complex is a quasi-isomorphism. `CategoryTheory.Functor.isZero_mapDerivedCategory_obj_Q_obj_of_acyclic` applies this when an additive functor preserving finite limits and colimits takes the representative complex to an acyclic one, using the comparison of termwise application with the induced derived functor.

`Stacks.Duality.OpenImmersion.isZero_derivedRestrict_Q_obj_of_acyclic` specializes to open restriction of scheme modules. `Stacks.Koszul.Truncation.isZero_derivedRestrict_koszulObject_of_acyclic` says the sheafified Koszul object restricts to zero on the union of principal opens when the restricted representative is acyclic. This last result assumes, rather than proves, acyclicity of that complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/Vanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
