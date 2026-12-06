# Sections on a principal open are localized sections

Module `StacksFrontier.AlgebraicGeometry.Properties.PrincipalOpens.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module sheaf on a scheme, let U be a quasi-compact quasi-separated open and f a function on U. The theorem `isLocalizedModule_restriction_basicOpen_of_qcqs` says the restriction map from sections over U to sections over the principal open of f has the universal property of module localization at the powers of f. The target is viewed as a module over functions on U through scalar restriction along the corresponding map on functions; this linear map is `Scheme.Modules.restrictionLinearMap`. The open U itself need not be affine. The proof reduces to `Scheme.Modules.isLocalizedModule_basicOpen_of_isCompact`, the same statement for another presentation of the restriction map.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01P7](https://stacks.math.columbia.edu/tag/01P7) | `isLocalizedModule_restriction_basicOpen_of_qcqs` | quasi-coherent modules |
| [01P7](https://stacks.math.columbia.edu/tag/01P7) | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | the structure sheaf, for a quasi-compact quasi-separated open |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.5 | `isLocalizedModule_restriction_basicOpen_of_qcqs` | H⁰, L = 𝒪_X, qcqs |
| EGA | I 1.4.1 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | special case |
| EGA | I 9.3.2 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | Case L = O |
| EGA | I 9.3.3 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | special case |
| EGA | III 1.2.2 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | special case |
| EGA | III 1.4.13 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | q = 0 and F = O_X |
| EGA | III 1.4.6 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | degree zero, F = O_X |
| EGA | III 2.1.2 | `AlgebraicGeometry.isLocalization_basicOpen_of_qcqs` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
