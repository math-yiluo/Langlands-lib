# J-2 schemes over Noetherian complete local rings

Module `StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_completeLocalRing` proves that a locally Noetherian scheme X with a locally finite type morphism to Spec R is J-2 when R is Noetherian, local and precomplete for its maximal ideal (`IsPrecomplete`). The proof gives the ring-theoretic J-2 condition on R, identifies it with the scheme condition on its spectrum, and applies ascent along locally finite type morphisms. Of the six classes of J-2 bases that the module docstring lists, only the complete local case is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07R5](https://stacks.math.columbia.edu/tag/07R5) | `isJ2_of_locallyOfFiniteType_over_completeLocalRing` | complete_local_case |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.12.8 | `isJ2_of_locallyOfFiniteType_over_completeLocalRing` |  |
| SGA | 5 I 3.1.1 | `isJ2_of_locallyOfFiniteType_over_completeLocalRing` | complete local base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwoStandardClasses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_dedekindDomain`, `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_field`, `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_int`, `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_localRing_of_dim_one`, `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_nagataRing_of_dim_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
