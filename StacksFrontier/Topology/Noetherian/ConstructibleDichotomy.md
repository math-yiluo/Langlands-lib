# Constructible sets in Noetherian spaces by a dichotomy on irreducible closed subsets

Module `StacksFrontier.Topology.Noetherian.ConstructibleDichotomy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Noetherian topological space X, a subset E is constructible exactly when, for every irreducible closed Z, either E ∩ Z contains a nonempty open subset of Z or E ∩ Z is not dense in Z. Constructible means `IsConstructibleSet` of `StacksFrontier.Topology.Constructible.InConstructible`: a finite union of sets U ∩ Vᶜ with U, V open and retrocompact.

## Main definitions and results

- `ContainsNonemptyOpenOf E Z`: some open U of X has U ∩ Z nonempty and U ∩ Z ⊆ E ∩ Z. `IsDenseIn E Z`: Z ⊆ closure (E ∩ Z).
- `isConstructibleSet_empty`, and `IsLocallyClosed.isConstructibleSet`: in a Noetherian space a locally closed set is constructible, every open being retrocompact.
- `isIrreducible_subset_of_subset_iUnion_isClosed`: an irreducible set contained in a finite union of closed sets lies in one of them, by induction on the number of sets.
- `containsNonemptyOpenOf_or_not_isDenseIn`: for X Noetherian, E constructible and Z irreducible (not necessarily closed), the dichotomy holds. If E ∩ Z is dense in Z, the closure of one piece Uᵢ ∩ Vᵢᶜ ∩ Z contains Z; then Z misses Vᵢ, meets Uᵢ, and Uᵢ ∩ Z ⊆ E.
- `exists_binary_reducible_decomposition`: a nonempty closed set that is not irreducible is the union of two closed proper subsets.
- `isConstructibleSet_inter_of_containsNonemptyOpen` and `isConstructibleSet_inter_of_not_isDenseIn`: for closed F with E ∩ F′ constructible for every closed F′ ⊊ F, each alternative of the dichotomy on F makes E ∩ F constructible (via E ∩ F = (U ∩ F) ∪ (E ∩ (F ∖ U)), resp. E ∩ F = E ∩ (closure (E ∩ F) ∩ F)).
- `constructibleSet_inter_of_dichotomy`: if the dichotomy holds on every irreducible closed subset, E ∩ F is constructible for every closed F, by well-founded induction on the closed subsets of the Noetherian space X, splitting reducible F by the previous decomposition.
- `constructible_iff_dichotomy_irreducible_closed` (Tag 053Z): the equivalence, from the two directions above with F = X.
- `isConstructible_of_constant_near_genericPoints`: on a Noetherian `QuasiSober` space T, if g : T → A is constant on a nonempty open subset of the closure of {y} for every y, then every level set {y | g y = a} satisfies Mathlib's `IsConstructible`. The dichotomy is checked at the generic point of each irreducible closed Z.

## Watch for

`isIrreducible_subset_of_subset_iUnion_isClosed` has the same statement as `irreducible_subset_finite_iUnion_closed` of `StacksFrontier.Topology.Constructible.IrreducibleMeet`. The equivalence is about `IsConstructibleSet`; only the last lemma concludes Mathlib's `IsConstructible`, converting a union of differences of retrocompact opens at the end of its proof.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [053Z](https://stacks.math.columbia.edu/tag/053Z) | `constructible_iff_dichotomy_irreducible_closed` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 9.1.5 | `IsLocallyClosed.isConstructibleSet` | special case |
| EGA | 0 9.1.7 | `IsLocallyClosed.isConstructibleSet` | sufficiency |
| EGA | 0 9.2.1 | `IsLocallyClosed.isConstructibleSet` | partial |
| EGA | IV 1.8.1 | `IsLocallyClosed.isConstructibleSet` | special case |
| EGA | IV 1.9.5 | `IsLocallyClosed.isConstructibleSet` | (v), special case |
| EGA | IV 10.1.1 | `IsLocallyClosed.isConstructibleSet` | special case |
| EGA | 0 2.1.7 | `isIrreducible_subset_of_subset_iUnion_isClosed` | more general |
| EGA | 0 9.2.2 | `containsNonemptyOpenOf_or_not_isDenseIn` | necessity |
| SGA | 1 IV 6.1 | `containsNonemptyOpenOf_or_not_isDenseIn` | necessity |
| EGA | 0 9.2.3 | `constructibleSet_inter_of_dichotomy` | partial |
| EGA | 0 9.3.2 | `constructibleSet_inter_of_dichotomy` | special case |
| SGA | 1 IV 6.1 | `constructibleSet_inter_of_dichotomy` | sufficiency |
| EGA | 0 9.2.3 | `constructible_iff_dichotomy_irreducible_closed` |  |
| SGA | 1 IV 6.1 | `constructible_iff_dichotomy_irreducible_closed` |  |
| EGA | 0 9.2.2 | `constructible_iff_dichotomy_irreducible_closed` | necessity |
| EGA | 0 9.3.2 | `constructible_iff_dichotomy_irreducible_closed` | special case |
| EGA | IV 9.2.5 | `constructible_iff_dichotomy_irreducible_closed` | more general |
| EGA | 0 9.2.3 | `isConstructible_of_constant_near_genericPoints` | partial |
| EGA | 0 9.3.2 | `isConstructible_of_constant_near_genericPoints` | sufficiency direction |
| SGA | 1 IV 6.1 | `isConstructible_of_constant_near_genericPoints` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Noetherian/ConstructibleDichotomy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 20 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
