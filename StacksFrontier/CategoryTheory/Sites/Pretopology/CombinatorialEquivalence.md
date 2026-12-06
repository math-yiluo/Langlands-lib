# Combinatorial equivalence of arrow families

Module `StacksFrontier.CategoryTheory.Sites.Pretopology.CombinatorialEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two indexed families with common target U (Mathlib's `PreZeroHypercover U`, possibly indexed in different universes) are `CombinatoriallyEquivalent` if there are index maps in both directions matching their source objects by equality and their arrows after transport along those equalities. The matches need not form inverse bijections, so repetition of members is immaterial. The module docstring also announces tautological equivalence, which compares sources only up to isomorphism; it is not defined in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00VU](https://stacks.math.columbia.edu/tag/00VU) | `CombinatoriallyEquivalent` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Pretopology/CombinatorialEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.PreZeroHypercover.CombinatoriallyEquivalent.symm`, `CategoryTheory.PreZeroHypercover.TautologicallyEquivalent`, `CategoryTheory.PreZeroHypercover.TautologicallyEquivalent.symm`, `CategoryTheory.PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent`, `CategoryTheory.PreZeroHypercover.presieve₀_le_of_combinatoriallyEquivalent`, `CategoryTheory.PreZeroHypercover.presieve₀_of_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
