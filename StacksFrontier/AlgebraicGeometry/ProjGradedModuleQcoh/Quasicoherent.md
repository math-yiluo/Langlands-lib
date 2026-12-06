# Presentations and restrictions of module sheaves

Module `StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A module sheaf N on `Spec R` whose underlying sheaf is localizing has a presentation (`AlgebraicGeometry.ProjectiveSpectrum.Proj.presentationOfIsLocalizing`): the canonical map from the sheaf associated to its global sections to N is then an isomorphism, and the presentation of that associated sheaf is transported along it. `presentationOver` carries a presentation of `N.restrict U.ι` on the open subscheme to a presentation of `N.over U` on the slice site via the colimit-preserving site equivalence.

For an open immersion `i : Y → X` and an isomorphism `e : U ≅ Y` over X, `restrictIsoOfIsoOver` identifies the restriction along i and then e with restriction to U. It uses composition of restrictions and the given equality `i ∘ e = U ↪ X`.

The module docstring announces the quasi-coherence of the sheaf on `Proj` associated to a graded module, and the chart localization statement it rests on; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjGradedModuleQcoh/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_chart_isLocalized`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_chart_isLocalized_mk`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_isQuasicoherent`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.awayι_image_basicOpen_mk`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.presentationOverBasicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
