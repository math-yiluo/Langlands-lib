# Shifting and normalizing dualizing complexes

Module `StacksFrontier.RingTheory.Dualizing.NormalizedShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`cochainSelfShiftEquiv` identifies each degree of the endomorphism cochains of a complex `I` with those of `I[n]`, using the signed shift isomorphisms. `cochainSelfShiftEquiv_delta` checks compatibility with the differential, and `homComplexSelfShiftIso` preserves `a • id` for each scalar `a`, so the induced endomorphism-complex isomorphism compares the homotheties.

Over a commutative Noetherian ring `R`, `isDualizingComplex_shift` preserves the three defining conditions under every shift (`hasFiniteInjectiveDimension_shift`, `finite_homology_shift`, `isDerivedHomothetyQuasiIso_shift`): a bounded injective representative shifts to one with shifted bounds, cohomology reindexes by `H^i(K[n]) ≅ H^{i+n}(K)` up to isomorphism, and the homothety quasi-isomorphism transports by the preceding comparison. Over a local ring, `isNormalizedDualizingComplex_congr` makes normalization invariant under isomorphism. `exists_isNormalizedDualizingComplex_shift` finds an integer `m` such that `K[-m]` is normalized: coinduction to the residue field is `k[0][m]` and commutes with shifts. See [Stacks 0A7L](https://stacks.math.columbia.edu/tag/0A7L).

The module docstring also announces that the normalizing shift is unique; that half is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.7 | `hasFiniteInjectiveDimension_shift` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/NormalizedShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.isNormalizedDualizingComplex_shift_iff_eq`, `Dualizing.shift_eq_zero_of_nonempty_iso_single_shift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
