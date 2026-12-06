# Irreducible sets in finite unions of closed sets

Module `StacksFrontier.Topology.Constructible.IrreducibleMeet`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`irreducible_subset_finite_iUnion_closed` proves that an irreducible subset Z of a topological space, contained in a finite union F₀ ∪ … ∪ Fₙ₋₁ of closed subsets (a family indexed by `Fin n`), is contained in one of them. The proof applies Mathlib's `isIrreducible_iff_sUnion_isClosed` to the finset of the sets Fᵢ.

The module docstring announces finite unions of locally closed subsets, the comparison of "contains an open dense subset of Z" with "dense in Z", and the criterion by a generic point; the file holds only the lemma above.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.7 | `irreducible_subset_finite_iUnion_closed` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Constructible/IrreducibleMeet.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `IsFiniteUnionLocallyClosed`, `IsOpenDenseSubsetOf`, `exists_open_closed_of_dense`, `irreducible_subset_closure_open_inter`, `open_dense_iff_dense`, `tfae_with_generic_point`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 13 others belong to declarations left out.
