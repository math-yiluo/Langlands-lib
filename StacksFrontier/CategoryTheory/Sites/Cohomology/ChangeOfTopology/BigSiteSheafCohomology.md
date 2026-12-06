# Exactness properties of restriction between sites

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous and cocontinuous functor `G` of sites such that presheaves with values in `A` have pointwise right Kan extensions along `G.op`, restriction of `A`-valued sheaves along `G` is a left adjoint and so preserves finite colimits (`preservesFiniteColimits_sheafPushforwardContinuous`). For abelian sheaves and `G` continuous, restriction preserves injective objects if both sites admit sheafification, the source site has pullbacks and equalizers preserved by `G`, and abelian presheaves have pointwise left Kan extensions along `G.op` (`preservesInjectiveObjects_sheafPushforwardContinuous`). Indeed lower shriek is then an exact left adjoint to restriction, by `gShriek_preservesFiniteLimits` and `gShriek_preservesFiniteColimits`, and a functor with an exact left adjoint preserves injectives.

The module docstring announces that restriction does not change global cohomology, with the supporting comparisons; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/BigSiteSheafCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
