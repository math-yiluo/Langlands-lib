# Derived sheafification into quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.DerivedTilde.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, with any chosen models of D(R) and D(𝒪_{Spec R}), `isQuasicoherent_homology_mapDerivedCategory_obj` proves that the functor D(R) → D(𝒪_{Spec R}) induced by the associated-sheaf functor M ↦ M̃ has quasi-coherent cohomology sheaves: since the associated-sheaf functor is exact, the n-th cohomology of the image of a complex L is the associated sheaf of the n-th cohomology of L. `derivedTilde` lifts it to the full subcategory of D(𝒪_{Spec R}) with quasi-coherent cohomology.

`derivedTildeCompι` identifies the composite with inclusion with the derived functor induced by associated sheaf. `derivedTildeFactors` identifies the result on complexes before localization with termwise associated sheaf followed by localization. The instance `derivedQuasicoherent_isStableUnderShift` says that having quasi-coherent cohomology is stable under shifts, by reindexing cohomology, and `derivedTilde_commShift` and `derivedTildeCompι_natTrans_commShift` give compatibility with shifts.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTilde/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
