# Relative pseudo-coherence under finite scalar restriction

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Finite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a compatible tower R→A→B of commutative rings, assume A is of finite type over R and B is finite as an A-module. For K in D(B), `isRelativelyPseudoCoherentFrom_and_isRelativelyPseudoCoherent_iff_restrictScalars` states that relative m-pseudo-coherence over R is equivalent to relative m-pseudo-coherence over R of K restricted to A. The same equivalence holds in all degrees simultaneously.

The proof compares polynomial presentations and reduces the finite algebra step to adjoining finitely many integral generators. Each monic relation gives a finite free algebra through which one compares the pseudo-coherence tests. Finiteness as an A-module, not just finite type, is the assumption on the second map.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0673](https://stacks.math.columbia.edu/tag/0673) | `isRelativelyPseudoCoherentFrom_and_isRelativelyPseudoCoherent_iff_restrictScalars` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Finite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
