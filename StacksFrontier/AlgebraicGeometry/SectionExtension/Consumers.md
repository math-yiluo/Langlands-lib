# Ample pullback from a section-ratio hypothesis

Module `StacksFrontier.AlgebraicGeometry.SectionExtension.Consumers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module `L` on `X` satisfying the premise `IsSectionRatio X L` (the surjectivity half of Stacks Tag 01PW for the structure sheaf), `basicOpenIsPow_of_isSectionRatio` expresses every basic open in a positive-degree nonvanishing open as another positive-degree nonvanishing open. `basicOpenIsPowNonvanishing_of_isSectionRatio` specializes to affine nonvanishing opens.

`isAmple_modulePullback_of_isSectionRatio` uses the affine version to prove ampleness of `i^*L`, assuming `L` ample, `i : X' ⟶ X` an immersion or a topological embedding, either `i` or `X'` quasi-compact, and `IsSectionRatio X L`. `amplePullbackGap_of_isSectionRatio` derives the relative pullback premise `AmplePullbackGap` from `IsSectionRatio` for all ample invertible modules in the fixed universe.

The module docstring also announces a relative ampleness result, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtension/Consumers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionExtension.isRelativelyAmple_of_hasRelativeTwistImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
