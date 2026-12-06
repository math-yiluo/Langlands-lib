# Restriction of homogeneous sections on Proj charts

Module `StacksFrontier.AlgebraicGeometry.ChartCocycleRigidity.DegreeSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f`, `unit_eq_restrictUnit` factors the unit of pullback–pushforward through the unit of restriction and the comparison `restrictFunctorIsoPullback` of restriction with pullback. On a global section, `pullbackSection_eq` identifies the pulled-back section with the image of the restricted section under that comparison, and `legDegree_of_pullbackSection` carries this through any morphism out of the pullback. `app_val_congr` reads an equation of morphisms of sheaves of modules on sections.

Applied to the inclusion of `Proj` charts for affine opens `W ⊆ U` of the base, `restrictTwistIso_degreeSection` shows that the chart-level comparison of [Tag 01NO](https://stacks.math.columbia.edu/tag/01NO) sends the restricted global section of a homogeneous element of degree `k` over `U` to the global section of its restriction to `W`, in every natural degree `k`.

The module docstring also announces the same statement read as a per-leg predicate, and the three-chart statement that the endomorphism cancelling the outer comparison against the two inner ones fixes a global section produced by all three; those are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ChartCocycleRigidity.app_of_top`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.app_val_congr_scheme`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.isLegDegreeSection`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.legEndo_val_app_top`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
