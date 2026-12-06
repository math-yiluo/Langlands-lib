# Linear comparison of Ext from the structure sheaf with first cohomology

Module `StacksFrontier.AlgebraicGeometry.Cohomology.ExtFromStructureSheafLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` with a morphism `f : X ⟶ Spec k` to a field `k`, `extOneLinearEquivCohomologyOverField` identifies `Ext¹(𝒪_X, F)` (Mathlib's model-independent `Abelian.Ext`, from `Stacks.Ample.unitModule X`) with `H¹(X, F) = cohomologyOverField k f F 1` as `k`-vector spaces, for any `F : X.Modules`; the `k`-linear structure on `X.Modules` is `Scheme.Modules.linearOverBase f`. The underlying additive map is `SpaceModules.extEquivModuleCohomology`, the comparison between Ext from the unit module and derived evaluation at the whole scheme.

For a sheaf of rings `R` on a space, `extEquivCohomology_naturality_one` and `extEquivModuleCohomology_naturality_one` show that the degree-one comparisons, with abelian-group-valued and module-valued cohomology, are natural in the coefficient module. `linear_cohomologyOverFieldFunctor` shows that `cohomologyOverFieldFunctor k f n` is `k`-linear, by identifying it with the right derived functor of `k`-linear global sections through scalar restriction. So `rightDerived_evaluation_map_smul_id_apply` computes `Hⁿ(X, a • 𝟙 F)` as multiplication by `a`. On Ext, scalar multiplication is composition with `a • 𝟙 F`, and the naturality formula then proves linearity of the additive identification.

`zExtOneLinearEquivCohomologyOverField` expresses the comparison in the locally small derived-category model `Scheme.Modules.hasDerivedCategory`, as morphisms `𝒪_X[0] ⟶ F[0]⟦1⟧`, through `Abelian.Ext.homLinearEquiv`. No properness, finite-dimensionality or quasi-coherence hypothesis is imposed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/ExtFromStructureSheafLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
