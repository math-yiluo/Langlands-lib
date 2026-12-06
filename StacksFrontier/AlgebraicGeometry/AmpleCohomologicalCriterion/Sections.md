# Vanishing of first cohomology gives surjectivity on sections

Module `StacksFrontier.AlgebraicGeometry.AmpleCohomologicalCriterion.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of module sheaves on a scheme `X` and an open `U`, if `H¹(U, A) = 0`, every section of `C` over `U` lifts to a section of `B` over `U` (`surjective_evaluation_map_g`). Here `H¹(U, -)` is the first right derived functor of the sections functor `SheafOfModules.evaluation X.ringCatSheaf (op U)`, with values in `Γ(X, U)`-modules.

The general lemma `epi_map_g_of_isZero` applies to any cohomological δ-functor: if the term for `A` in degree `n+1` vanishes, the map from the term for `B` to the term for `C` in degree `n` is an epimorphism, by exactness before the connecting map. `sectionsDeltaFunctor` is the right derived δ-functor of sections over `U` (with the instance `evaluation_additive`), which gives the epimorphism in degree zero (`epi_rightDerived_zero_map_g`); identifying degree zero with sections gives `epi_evaluation_map_g`, and epimorphisms of modules are surjective. This is a cohomological input to [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P), not the ampleness criterion itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
