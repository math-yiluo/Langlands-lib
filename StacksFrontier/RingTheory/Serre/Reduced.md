# A nonzerodivisor in the maximal ideal of a reduced local ring

Module `StacksFrontier.RingTheory.Serre.Reduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A reduced Noetherian local ring of positive dimension has a nonzerodivisor in its maximal ideal. `exists_regular_mem_maximalIdeal` uses that associated primes of a reduced ring are minimal and that the zero divisors are their union. Prime avoidance rules out containment of the maximal ideal in this finite union in positive dimension.

The module docstring announces Serre's criterion for reducedness (Stacks 031R), that a Noetherian ring is reduced exactly when it has (R₀) and (S₁); the criterion and the predicates for these conditions are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Serre/Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 3 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 19 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
