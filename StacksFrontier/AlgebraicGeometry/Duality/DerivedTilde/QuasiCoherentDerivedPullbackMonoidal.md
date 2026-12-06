# Strong monoidality of quasi-coherent derived pullback

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullbackMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism of schemes f : X ⟶ Y, `Stacks.Duality.quasiCoherentDerivedPullbackMonoidal` equips Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X) with a strong monoidal structure for the monoidal structures `quasiCoherentDerivedMonoidal` (derived tensor products, structure sheaf units). `derivedPullbackDerivedMonoidal` first gives a strong monoidal structure on Lf^* : D(𝒪_Y) ⥤ D(𝒪_X) in the locally small models. `derivedPullbackCanonicalMonoidal` transports it to the canonical tensor, then `quasiCoherentDerivedPullbackSubcategoryMonoidal` restricts it to the full subcategories closed under tensor. No flatness hypothesis is imposed on f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedPullbackMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
