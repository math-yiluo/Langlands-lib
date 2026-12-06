# Intersections of quasi-compact opens in spectral spaces

Module `StacksFrontier.Topology.Spectral.QuasiCompactOpenInter`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let W be a subset of a spectral space X. The namespace `SpectralSubset` defines three of the conditions of Tag 0A31: `IsStableCompact W` (W is quasi-compact and stable under generalization), `IsGeneralizationsOfCompact W` (W = `generalizationsOf E` for a quasi-compact E, where `generalizationsOf E` is the set of x with x ⤳ y for some y ∈ E) and `IsInterCompactOpen W` (W is the intersection of a set of quasi-compact opens).

## Main results

- `isInterCompactOpen_of_isGeneralizationsOfCompact`: the generalizations of a quasi-compact E are the intersection of the quasi-compact opens containing E, so condition (3) implies condition (4).
- `quasiSober_of_stableUnderGeneralization` and `quasiSeparated_of_stableUnderGeneralization`: a subspace stable under generalization is quasi-sober and quasi-separated; by `prespectral_of_stableUnderGeneralization` it is prespectral if it is also quasi-compact.
- `spectralSpace_of_isStableCompact`: if `IsStableCompact W`, then W with the subspace topology is spectral (conclusion (a)).
- `nonempty_iInter_inter_of_directed`: for a nonempty family U of quasi-compact opens, directed under ⊇, and a closed C with every U i ∩ C nonempty, the intersection ⋂ i, (U i ∩ C) is nonempty.
- `exists_subset_of_subset_isOpen`: for a nonempty family U of quasi-compact opens such that every U i ∩ U j contains some U k, every open V containing W = ⋂ i, U i contains some U i (conclusion (c)).

The first result uses the basis of quasi-compact opens: a point that generalizes no point of E has a closure disjoint from E, and a quasi-compact open lies between E and the complement of that closure. The other proofs pass to Mathlib's `constructibleTopology`, which is quasi-compact and in which quasi-compact opens are clopen: a quasi-compact subset stable under generalization is closed there, which gives the quasi-compactness of intersections, and the finite intersection property gives the last two results.

## Watch for

The module docstring announces the equivalence of all five conditions of Tag 0A31 and the homeomorphism of W with an inverse limit of the U i; the file defines only three of the conditions and proves only the implication from (3) to (4).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A31](https://stacks.math.columbia.edu/tag/0A31) | `spectralSpace_of_isStableCompact` | conclusion (a): W is spectral |
| [0A31](https://stacks.math.columbia.edu/tag/0A31) | `exists_subset_of_subset_isOpen` | conclusion (c): some U_i ⊆ V |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 9.1.11 | `quasiSober_of_stableUnderGeneralization` | 9.1.11 g), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Spectral/QuasiCompactOpenInter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 15 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
