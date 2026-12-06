# Perfectness over a flat algebra with bounded fibre global dimension

Module `StacksFrontier.Homology.Perfect.FibreDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A → B be a flat map of commutative rings such that every fibre ring B ⊗_A κ(p) has global dimension (`ringGlobalDimension`) at most d. Let K in `D(B)` be pseudo-coherent, and assume every bounded-above flat representative of the underlying complex of A-modules has termwise Tor amplitude in [a, b]. Then `isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le` [stacks 068X] shows that K is perfect over B, has a flat representative supported in [a−d, b], and every bounded-above flat representative of K has termwise Tor amplitude in [a−d, b].

The proof applies the fibrewise criterion [stacks 068V] over B: on a bounded-above finite free representative of K, the projection formula turns the hypothesis over A into vanishing of cohomology of the base change to the fibre ring outside [a, b], and `hasTorAmplitudeIn_of_ringGlobalDimension_le` (a complex of flat modules with cohomology in [a, b] over a ring of global dimension ≤ d has termwise Tor amplitude in [a−d, b], proved by induction on projective dimension in `isZero_homology_tensorComplex_of_hasProjectiveDimensionLE`) gives the bound at κ(q).

`hasTorAmplitudeIn_flatRepresentative_of_hasTorAmplitude` derives the termwise hypothesis from derived Tor amplitude against any certified derived tensor product. The module docstring also announces a criterion for flat local homomorphisms with regular closed fibre [stacks 09PC], which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [068X](https://stacks.math.columbia.edu/tag/068X) | `isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VII 3.7.6 | `shortExact_tensorComplex` | special case |
| SGA | 6 III 4.4 | `isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/FibreDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 21 are kept. The 4 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.closedFibreAlgEquiv`, `StacksDraft.Perfect.closedFibreIso`, `StacksDraft.Perfect.isPerfect_and_torAmplitude_of_flat_local_of_regular_closedFibre`, `StacksDraft.Perfect.ringGlobalDimension_le_of_isRegularLocalRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
