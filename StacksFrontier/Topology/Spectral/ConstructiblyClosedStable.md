# Constructibly closed sets stable under specialization

Module `StacksFrontier.Topology.Spectral.ConstructiblyClosedStable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a spectral space and E ⊆ X closed for the constructible topology (`IsClosed[constructibleTopology X] E`). `mem_closure_iff_exists_specializes_of_isClosed_constructibleTopology`: every point x of the closure of E is a specialization y ⤳ x of some y ∈ E. The sets U ∩ E, for U a quasi-compact open neighbourhood of x, are constructibly closed and have the finite intersection property, since a finite intersection of such U is an open neighbourhood of x and so meets E. Compactness of the constructible topology gives a point y in all of them, and y ⤳ x because the quasi-compact opens form a basis.

`isClosed_of_isClosed_constructibleTopology_of_stableUnderSpecialization`: if E is moreover stable under specialization, then E is closed in X.

Despite its name, the first theorem states only one implication, not an equivalence. The module docstring also announces the dual statement for constructibly open sets stable under generalization and a combined statement, which the file does not contain.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 XV 3.3 | `isClosed_of_isClosed_constructibleTopology_of_stableUnderSpecialization` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Spectral/ConstructiblyClosedStable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `isOpen_of_isOpen_constructibleTopology_of_stableUnderGeneralization`, `specializes_and_isClosed_and_isOpen_of_constructible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
