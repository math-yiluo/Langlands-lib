# Finite refinements by quasi-compact opens

Module `StacksFrontier.Topology.Bases.QuasiCompactOpens`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a subset U of a topological space X, `HasCofinalCompactRefinements U` says: every covering of U by opens V k (indexed by any type K) is refined by a finite family of quasi-compact opens W j, indexed by a finset of a type in `Type`, whose union is exactly U, whose pairwise intersections W j ∩ W j' are quasi-compact, and each of which lies in some V k.

`hasCofinalCompactRefinements_of_isCompact_isOpen` proves this for every quasi-compact open U when X is a `PrespectralSpace` (the quasi-compact opens form a basis) and a `QuasiSeparatedSpace` (intersections of two quasi-compact opens are quasi-compact). The two hypotheses are explicit arguments, not instances. The proof chooses, for each x ∈ U, a quasi-compact basic open containing x inside some V k ∩ U, extracts a finite subcover from the quasi-compactness of U, and gets the pairwise intersections from quasi-separatedness.

The module docstring, after Tag 0069, also announces that X is locally quasi-compact and that every quasi-compact open is retrocompact; the file does not prove these.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Bases/QuasiCompactOpens.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `isRetrocompact_of_isCompact_isOpen`, `locallyCompactSpace_and_isRetrocompact_and_hasCofinalCompactRefinements`, `locallyCompactSpace_of_hasBasisOfCompactOpens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
