# Nagata rings among fields and Dedekind domains

Module `StacksFrontier.RingTheory.Nagata.Examples`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isNagataRing_field_and_int_and_isDedekindDomain`, proved by `Stacks.Nagata.FieldAndDedekindDomain.solution`, states that every field, the ring `ℤ`, and every Dedekind domain `R` with `CharZero R` are Nagata rings (`StacksIsNagataRing`). `StacksIsNagataRing.of_field` is the field case on its own.

Each prime quotient is checked. A field is Japanese because its integral closure in a finite extension is the whole finite-dimensional extension; this covers every quotient by a maximal ideal, hence every prime quotient of a field and every nonzero prime quotient of a Dedekind domain. For the zero prime of a Dedekind domain, integral closedness gives N-1, and the characteristic-zero equivalence `N1_iff_N2` gives N-2. The integer case is the Dedekind case at `ℤ`.

The conjunction covers items (1), (3) and (4) of Tag 0335; comments in the file refer item (2) to Tag 032W and item (5) to Tag 0334. The docstring of the conjunction names separate theorems for `ℤ` and for Dedekind domains, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0335](https://stacks.math.columbia.edu/tag/0335) | `isNagataRing_field_and_int_and_isDedekindDomain` | Items (1), (3) and (4) as one conjunction, since they share one proof; item (1) is also `StacksIsNagataRing.of_field`. Item (2) is Tag 032W and item (5) with the closing clause "and in particular universally Japanese" is Tag 0334, both tagged 0335 below. Nagata is `StacksIsNagataRing` (032R(2)) and universally Japanese is `IsUniversallyJapaneseRing` (032R(1)). See the module docstring. |
| [0335](https://stacks.math.columbia.edu/tag/0335) | `StacksIsNagataRing.of_field` | (1) Fields. |
| [0335](https://stacks.math.columbia.edu/tag/0335) | `StacksIsNagataRing.of_isPrecomplete_maximalIdeal` | (2) Noetherian complete local rings, which is Tag 032W. |
| [0335](https://stacks.math.columbia.edu/tag/0335) | `isNagataRing_tfae` | (5) Finite type ring extensions of any of the above, which is the implication (1) ⇒ (2) of Tag 0334, and the closing clause "and in particular universally Japanese", which is its implication (1) ⇒ (3). |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Nagata/Examples.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Int.isNagataRing`, `IsNagataRing.of_isDedekindDomain_of_charZero`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsNagataRing.of_field` is `StacksIsNagataRing.of_field` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 5 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
