# Projective space over a scheme

Module `StacksFrontier.AlgebraicGeometry.Limits.ProjectiveSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ProjectiveSpaceZ n` is the `Proj` of the polynomial ring over a universe-lifted `ℤ` in `n + 1` variables with total-degree grading. `gradeZeroEquiv` identifies the coefficient ring with the degree-zero part via the constant polynomials. The map `Proj.toSpecZero` to the spectrum of the degree-zero part is proper, and that spectrum is a terminal scheme by `specGradeZeroIsTerminal`, yielding `isProper_terminal_from`.

`StacksProjectiveSpace n S` over a scheme `S` is the pullback of this integral model along `S → Spec ℤ`, with `Spec ℤ` the terminal scheme. Its structure morphism is proper by base change (`instIsProperOver`), and the total space is quasi-compact when `S` is. For `g : S → T`, `baseChangeIso` identifies `ℙⁿ_T ×_T S` with `ℙⁿ_S` by composing pullback comparisons, and `baseChangeIso_hom_over` gives compatibility with the projection to `S`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProjectiveSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.ProjectiveSpace` is `AlgebraicGeometry.StacksProjectiveSpace` here; `AlgebraicGeometry.ProjectiveSpace.baseChangeIso` is `AlgebraicGeometry.StacksProjectiveSpace.baseChangeIso` here; `AlgebraicGeometry.ProjectiveSpace.baseChangeIso_hom_over` is `AlgebraicGeometry.StacksProjectiveSpace.baseChangeIso_hom_over` here; `AlgebraicGeometry.ProjectiveSpace.gradeZeroEquiv` is `AlgebraicGeometry.StacksProjectiveSpace.gradeZeroEquiv` here; `AlgebraicGeometry.ProjectiveSpace.instCompactSpaceCarrierCarrierCommRingCat` is `AlgebraicGeometry.StacksProjectiveSpace.instCompactSpaceCarrierCarrierCommRingCat` here; `AlgebraicGeometry.ProjectiveSpace.instFiniteTypeSubtypeMvPolynomialMemSubmoduleHomogeneousSubmoduleOfNatNatOfFinite` is `AlgebraicGeometry.StacksProjectiveSpace.instFiniteTypeSubtypeMvPolynomialMemSubmoduleHomogeneousSubmoduleOfNatNatOfFinite` here; `AlgebraicGeometry.ProjectiveSpace.instIsProperOver` is `AlgebraicGeometry.StacksProjectiveSpace.instIsProperOver` here; `AlgebraicGeometry.ProjectiveSpace.instIsScalarTowerSubtypeMvPolynomialMemSubmoduleHomogeneousSubmoduleOfNatNat` is `AlgebraicGeometry.StacksProjectiveSpace.instIsScalarTowerSubtypeMvPolynomialMemSubmoduleHomogeneousSubmoduleOfNatNat` here; `AlgebraicGeometry.ProjectiveSpace.isProper_terminal_from` is `AlgebraicGeometry.StacksProjectiveSpace.isProper_terminal_from` here; `AlgebraicGeometry.ProjectiveSpace.over` is `AlgebraicGeometry.StacksProjectiveSpace.over` here; `AlgebraicGeometry.ProjectiveSpace.over_hom` is `AlgebraicGeometry.StacksProjectiveSpace.over_hom` here; `AlgebraicGeometry.ProjectiveSpace.specGradeZeroIsTerminal` is `AlgebraicGeometry.StacksProjectiveSpace.specGradeZeroIsTerminal` here; `AlgebraicGeometry.ProjectiveSpace.toProjectiveSpaceZ` is `AlgebraicGeometry.StacksProjectiveSpace.toProjectiveSpaceZ` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
