# Derived tensor composition when the first algebra is the base ring

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeUnitBaseAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `B,C` differential graded `R`-algebras in the common universe. Put `A = R` in degree zero with zero differential. The map `DifferentialGraded.unitTensorDown` sends `r ⊗ b` to `r • b`. It preserves degrees and differentials, and intertwines the right `B`-actions. With inverse `b ↦ 1 ⊗ b` it gives `unitBaseChangeIso`, the isomorphism between the regular right module of `B` and `(R ⊗_R B)_B`.

The theorem `isIso_derivedTensorBaseChangeComparison_degreeZeroBase` proves that the canonical map of Tag 0BZ4 is an isomorphism for this `A`. The map reduces to the derived-to-ordinary tensor comparison at the regular right `B`-module, which is invertible because that module is left orthogonal to the acyclic modules in the homotopy category. No K-flatness of `C` is required.

For an `(A,B)`-bimodule `N` and a `(B,C)`-bimodule `N'`, `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoDegreeZeroBase` gives the isomorphism from the composite of their derived tensor functors to the derived tensor functor of the composite of their property-(P) replacements, using the proved comparison as the remaining hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZ4](https://stacks.math.columbia.edu/tag/0BZ4) | `isIso_derivedTensorBaseChangeComparison_degreeZeroBase` | the canonical map is an isomorphism when the first algebra is the base ring in degree zero |
| [0BZ5](https://stacks.math.columbia.edu/tag/0BZ5) | `derivedTensorFunctorCompIsoDegreeZeroBase` | unconditionally when the first algebra is the base ring in degree zero |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeUnitBaseAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
