# Comparing derived coextension in two derived models

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomModelComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For commutative rings `A`, `B` in one universe `u` and `f : A →+* B`, derived coextension `RHom_A(B, −)` (`Dualizing.AnyModel.derivedHom`) can be taken at two models of the derived categories of modules: the standard one (`HasDerivedCategory.standard`) and the locally small one of Stacks Tag 079Q (`Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian`).

- `Dualizing.AnyModel.derivedHomModelIso`: the two readings agree up to the comparison equivalences `Stacks.Injectives.grothendieckModelEquiv` on source and target. Both are total right derived functors of the same functor on the homotopy category, so `StacksDraft.DerivedModel.rightDerivedModelIso`, the uniqueness of a total right derived functor transported across a comparison of models, applies.
- `Dualizing.AnyModel.nonempty_derivedHom_locallySmall_iso_of_standard_iso`: an isomorphism `RHom_A(B, K) ≅ L` at the standard model gives one at the locally small model, for the same objects `K` and `L` (the two models have the same objects and the comparison is the identity on them).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomModelComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
