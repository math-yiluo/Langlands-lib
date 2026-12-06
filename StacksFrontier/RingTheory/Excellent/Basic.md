# Quasi-excellent and excellent rings

Module `StacksFrontier.RingTheory.Excellent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsQuasiExcellent R` says that `R` is Noetherian, a G-ring and J-2; `IsExcellent R` adds that `R` is universally catenary (Stacks 07QT).

- `isQuasiExcellent_and_isExcellent_of_essFiniteType`: an algebra essentially of finite type over a quasi-excellent (excellent) ring is quasi-excellent (excellent). Such an algebra is Noetherian and a G-ring by earlier results; for J-2 and universal catenarity, a finite-type algebra over it is a localization of a ring isomorphic to a finite-type algebra over the base, and both properties pass to localizations (private lemmas).
- `isNagataRing_of_isQuasiExcellent`: a quasi-excellent ring is Nagata. A quasi-excellent domain is N-1: J-1 gives a nonzero `f` with `A_f` regular, hence normal, and the G-ring property makes the completion of each localization at a maximal ideal reduced.
- `isExcellent_of_standard_classes_and_finiteType`: fields, Noetherian local rings precomplete for the maximal ideal, `ℤ`, Dedekind domains with fraction field of characteristic zero, and finite-type algebras over excellent rings are excellent. Regular rings are universally catenary, which covers the fields, `ℤ` and the Dedekind domains.

The module docstring also describes Tag 0BJ0 (a Noetherian local ring is Nagata exactly when its formal fibres are geometrically reduced); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07QT](https://stacks.math.columbia.edu/tag/07QT) | `IsQuasiExcellent` | (1) |
| [07QT](https://stacks.math.columbia.edu/tag/07QT) | `IsExcellent` | (2) |
| [07QU](https://stacks.math.columbia.edu/tag/07QU) | `isQuasiExcellent_and_isExcellent_of_essFiniteType` |  |
| [07QV](https://stacks.math.columbia.edu/tag/07QV) | `isNagataRing_of_isQuasiExcellent` |  |
| [07QW](https://stacks.math.columbia.edu/tag/07QW) | `isExcellent_of_standard_classes_and_finiteType` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.8.2 | `IsQuasiExcellent` | (ii), (iii) |
| EGA | IV 7.8.2 | `IsExcellent` |  |
| EGA | IV 7.8.2 | `isUniversallyCatenary_of_essFiniteType` | Direction |
| EGA | IV 7.8.3 | `isQuasiExcellent_and_isExcellent_of_essFiniteType` | more general |
| EGA | IV 7.8.4 | `isQuasiExcellent_and_isExcellent_of_essFiniteType` | more general |
| EGA | IV 7.8.4 | `isN1_of_isQuasiExcellent_domain` | partial, special case |
| EGA | IV 7.8.3 | `isNagataRing_of_isQuasiExcellent` | more general |
| EGA | IV 7.8.4 | `isNagataRing_of_isQuasiExcellent` | (iii) |
| EGA | IV 5.6.4 | `isUniversallyCatenary_of_isRegularRing` | special case |
| EGA | IV 7.8.3 | `isExcellent_of_standard_classes_and_finiteType` | (iii), part of (ii) |
| EGA | IV 7.8.6 | `isExcellent_of_standard_classes_and_finiteType` | (i), affine case |
| EGA | IV 6.12.6 | `isExcellent_of_standard_classes_and_finiteType` | special case |
| SGA | 3 VIB 10.10 | `isExcellent_of_standard_classes_and_finiteType` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Excellent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `isNagataRing_iff_formalFibers_geometricallyReduced`, `isReduced_tensor_completion_finite_extension`, `isReduced_tensor_completion_of_isNagataRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
