# Sections of a graded module sheaf on an affine Proj chart

Module `StacksFrontier.AlgebraicGeometry.ProjGradedModuleQcoh.ChartSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `i : X ⟶ Y`, a module `𝒩` on `Y`, and opens `V ⊆ X`, `W = i(V)`, `imageSectionsIso` identifies sections of the restriction of `𝒩` along `i` over `V` with sections of `𝒩` over `W`. `imageSectionsIso_smul` computes scalar transport through the ring map on sections. For a homogeneous `f` of positive degree, `awayι_appIso_top_inv` shows that the scalar action of the coordinate ring `S₍f₎` on the whole affine chart `Spec S₍f₎ ≅ D₊(f)` is Mathlib's comparison map `AlgebraicGeometry.Proj.awayToSection`. The proof compares the induced ring maps via the factorization of the chart immersion and the global-sections formula for `D₊(f) ≅ Spec S₍f₎`.

For a graded module, `associatedModuleSheafStandardOpenEquiv_symm_apply` identifies the inverse of the standard-open equivalence with `degreeZeroToSection`, from the degree-zero localization to sections. `associatedModuleSheafStandardOpenEquiv_degreeZeroToSection` gives the resulting cancellation in the opposite direction.

The module docstring also announces the chart sections over a general open as a degree-zero localization, the isomorphy of the comparison map and compatibility with restriction; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjGradedModuleQcoh/ChartSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpectrum.Proj.awayι_appIso_inv`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartDegreeZeroEquiv`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.imageSectionsIso_naturality`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.isIso_awayToSection`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.standardOpenEquiv_restrict`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.surjective_awayToSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
