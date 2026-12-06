# Quasi-coherence as a universal-arrow condition

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.QuasiCoherenceOnAChaoticSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isQuasicoherentOnSite_iff_isUniversalArrow`: in the bottom topology (`J = ⊥`), a sheaf of modules over a sheaf of rings `R`, not assumed commutative, is quasi-coherent exactly when every restriction map `F(V) ⟶ F(U)` is a universal arrow (`IsUniversalArrow`) for restriction of scalars along `R(V) ⟶ R(U)`. `isUniversalArrow_iff_isIso`: for any adjunction `L ⊣ G`, a morphism `g : X ⟶ G.obj Y` is a universal arrow exactly when its adjoint transpose is invertible; so where extension of scalars exists, the condition says the base-change maps are invertible. `IsUniversalArrow.of_iso` gives invariance under compatible isomorphisms. A cover in this topology has a member admitting a section. This allows local presentations to give the test on slices, because the base-change condition passes through sums and cokernels. Conversely, on each slice the universal-arrow property lets generators at its terminal object generate at all objects, and the same procedure applied to the kernel supplies relations. This is an underived criterion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/QuasiCoherenceOnAChaoticSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
