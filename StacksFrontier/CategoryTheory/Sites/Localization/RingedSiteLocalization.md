# Localization of a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Localization.RingedSiteLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, J, O)` and an object `U` of `C`, `RingedSite.over X U` is the ringed site with underlying category `Over U`, topology `J.over U` and structure sheaf `O.over U`, the restriction of `O` along the slice projection; its object universe is raised to `max u v`. `over_O` and `over_O_obj_obj` hold by definition: the structure sheaf is `O.over U`, and at the slice object `V ⟶ U` its value is `O(V)`. The module docstring also announces the structure map of the localization and the localization morphism of topoi, which are not in the file.

References: Stacks Tags [00Y0](https://stacks.math.columbia.edu/tag/00Y0) and [04IX](https://stacks.math.columbia.edu/tag/04IX).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Localization/RingedSiteLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.overFsharp`, `AlgebraicGeometry.RingedSite.overFsharp_eq`, `AlgebraicGeometry.RingedSite.overMorphismOfTopoi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
