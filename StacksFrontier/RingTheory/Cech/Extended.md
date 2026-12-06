# The degree-zero index of the extended Čech complex

Module `StacksFrontier.RingTheory.Cech.Extended`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ExtendedAlternatingCech.Idx r p` is the type of p-element subsets of `Fin r`, the index type of the degree-p term of the extended alternating Čech complex. The instance `ExtendedAlternatingCech.instUniqueIdxZero` says that `Idx r 0` has exactly one element, the empty subset.

The module docstring describes the extended alternating Čech complex, its terms, differentials and identifications; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Cech/Extended.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 2 are kept. The 42 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
