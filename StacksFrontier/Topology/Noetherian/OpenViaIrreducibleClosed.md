# Openness in a Noetherian space tested on irreducible closed subsets

Module `StacksFrontier.Topology.Noetherian.OpenViaIrreducibleClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Topology.isOpen_iff_inter_irreducible_closed` (Tag 0541) proves that a subset E of a Noetherian topological space X is open if and only if, for every irreducible closed Y ⊆ X, either E ∩ Y = ∅ or some open V of X has V ∩ Y nonempty and V ∩ Y ⊆ E, that is, E ∩ Y contains a nonempty open subset of Y. The forward direction takes V = E and does not use Noetherianity.

The converse is `Topology.isOpen_of_inter_irreducible_closed`. If a point x ∈ E lay in the closure C of Eᶜ, write C as a finite union of irreducible closed sets, make the union irredundant with `Topology.exists_irredundant_finite_subcover`, and let Y be a member containing x and D the union of the others, closed by `Topology.isClosed_biUnion_ne`. Then `Topology.not_exists_isOpen_inter_subset_of_subset_closure_compl` shows that no open V has V ∩ Y nonempty and contained in E: by irreducibility V ∩ Y meets Dᶜ, so V ∖ D meets Eᶜ at a point that must lie in Y ∩ V ⊆ E. This contradicts the hypothesis on Y, which E meets at x.

The other lemmas are general: `TopologicalSpace.Closeds.coe_sSup_of_finite` says that the supremum of a finite set of closed subsets is their union, `exists_irredundant_finite_subcover` shrinks any finite cover of a set by closed sets to one in which no member lies in the union of the others, and `Topology.subset_union_biUnion_ne_of_subset_biUnion` splits one member off a finite cover. None of these needs Noetherianity.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0541](https://stacks.math.columbia.edu/tag/0541) | `isOpen_iff_inter_irreducible_closed` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 9.2.6 | `isOpen_iff_inter_irreducible_closed` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Noetherian/OpenViaIrreducibleClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
