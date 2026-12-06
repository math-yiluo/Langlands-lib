# Proj of a one-variable polynomial ring

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjOfPolynomialOneVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring A, with A[T] represented as `MvPolynomial (Fin 1) A` graded by total degree and T = `X 0` of degree one, `oneVariable_basicOpen_X_zero_eq_top` proves that D₊(T) is all of Proj by generation in degree one. The chart inclusion is consequently an isomorphism. `oneVariableFromZeroEquiv` identifies degree zero of the homogeneous localization away from T with the constants by the canonical localization map: a homogeneous fraction aTⁿ/Tⁿ is a. Therefore `isIso_toSpecZero_oneVariable` makes the canonical map to the degree-zero spectrum invertible, and `oneVariableProjIsoSpec` identifies the result with Spec A. The formula for its forward map announced by the module docstring is not stated in the file; it holds by the definition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MI](https://stacks.math.columbia.edu/tag/01MI) | `isIso_toSpecZero_oneVariable` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjOfPolynomialOneVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpace.oneVariableProjIsoSpec_hom`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.ProjectiveSpace.coe_oneVariableFromZeroEquiv` is `AlgebraicGeometry.StacksProjectiveSpace.coe_oneVariableFromZeroEquiv` here; `AlgebraicGeometry.ProjectiveSpace.isIso_awayι_oneVariable` is `AlgebraicGeometry.StacksProjectiveSpace.isIso_awayι_oneVariable` here; `AlgebraicGeometry.ProjectiveSpace.isIso_ofHom_fromZeroRingHom_oneVariable` is `AlgebraicGeometry.StacksProjectiveSpace.isIso_ofHom_fromZeroRingHom_oneVariable` here; `AlgebraicGeometry.ProjectiveSpace.isIso_toSpecZero_oneVariable` is `AlgebraicGeometry.StacksProjectiveSpace.isIso_toSpecZero_oneVariable` here; `AlgebraicGeometry.ProjectiveSpace.oneVariableFromZeroEquiv` is `AlgebraicGeometry.StacksProjectiveSpace.oneVariableFromZeroEquiv` here; `AlgebraicGeometry.ProjectiveSpace.oneVariableProjIsoSpec` is `AlgebraicGeometry.StacksProjectiveSpace.oneVariableProjIsoSpec` here; `AlgebraicGeometry.ProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top` is `AlgebraicGeometry.StacksProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
