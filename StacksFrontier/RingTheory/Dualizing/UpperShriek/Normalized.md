# Reindexing cohomology under shifts

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.Normalized`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A`, an object `K` of the derived category of `A`-modules and integers `n`, `i`, `Dualizing.homologyShiftIso` is an isomorphism `H^i(K⟦n⟧) ≅ H^(n+i)(K)`. It is the component at `K` of the shift isomorphism `shiftIso n i (n + i)` of the degree-zero homology functor.

The module docstring announces results on normalized dualizing complexes and upper shriek; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/Normalized.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
