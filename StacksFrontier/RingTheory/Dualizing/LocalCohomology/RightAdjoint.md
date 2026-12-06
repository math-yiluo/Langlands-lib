# Local cohomology as a right adjoint

Module `StacksFrontier.RingTheory.Dualizing.LocalCohomology.RightAdjoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A` and a finitely generated ideal `I`, `localCohomologyRightAdjoint` chooses a right adjoint `RΓ_{V(I)}` to the inclusion `D_{I^∞-torsion}(A) → D(A)`; `localCohomologyAdjunction` gives the adjunction. The full subcategory is defined by power torsion of all cohomology modules, not a common exponent.

`localCohomologyRightAdjoint_nonempty` identifies the subcategory with the common kernel of derived localizations at a finite generating set. Their units satisfy the localization identities and each localization preserves every other kernel. The resulting coreflection maps give the Hom bijections, with naturality from uniqueness of factorization.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0952](https://stacks.math.columbia.edu/tag/0952) | `localCohomologyRightAdjoint` | RΓ_Z : D(A) → D_{I^∞-torsion}(A) of (47.9.0.1), right adjoint to the inclusion |
| [0A6R](https://stacks.math.columbia.edu/tag/0A6R) | `localCohomologyRightAdjoint` | local_cohomology_right_adjoint |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalCohomology/RightAdjoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
