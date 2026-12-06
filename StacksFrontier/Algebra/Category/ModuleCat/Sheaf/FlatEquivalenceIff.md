# Flatness and local factorization of a single relation

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatEquivalenceIff`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with a sheaf of commutative rings `O`, `Stacks.SheafOfModules.isFlat_iff_hasLocalSingleRelationFactorizations_freeUniverse` states that a sheaf of `O`-modules is flat exactly when every finite relation `∑ᵢ aᵢ • sᵢ = 0` among sections factors locally through a finite free module by a matrix annihilating the restricted relation. Local factorization is over a covering sieve. The proof pairs the two implications `hasLocalSingleRelationFactorizations_of_isFlat_freeUniverse` and `isFlat_of_hasLocalSingleRelationFactorizations_freeUniverse` of other files.

The site must be such that forgetting commutativity preserves the sheaf condition, with weak sheafification for abelian groups, and the identification of its weak equivalences with locally bijective maps. The section universe is independent of the two site universes. The module docstring also announces the version for a finite matrix of relations; it is not in this file.

Stacks Project, Tag 08FC, parts (1) and (2).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 8.2.11 | `isFlat_iff_hasLocalSingleRelationFactorizations_freeUniverse` | (a), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatEquivalenceIff.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isFlat_iff_hasLocalFiniteRelationFactorizations`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
