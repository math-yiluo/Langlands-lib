# One-sided Tor amplitude and K-flat representatives

Module `StacksFrontier.Homology.TorAmplitude.KFlatRepresentative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, with modules in the universe of `R` and the standard model of the derived category, the file proves the one-sided flat-representative criterion for Tor amplitude.

## Main results

- `hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative`: for a certified derived tensor bifunctor `T : CochainComplex.DerivedTensor.DerivedTensorProduct R` and `K` in `D(R)`, the cohomology of `K ⊗ᴸ M[0]` vanishes in every degree below `a` for every module `M` if and only if `K ≅ Q E` for a complex `E` that is K-flat (`StacksKFlat`), has flat terms and is strictly concentrated in degrees `≥ a`.
- `hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical`: the same equivalence for the canonical bifunctor `CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R`, obtained by instantiating the first.

At a K-flat complex `E` the cohomology of `K ⊗ᴸ M[0]` is that of the termwise tensor `E ⊗ M`: resolve `M` by a bounded above complex of projectives, which is K-flat, use the comparison of `T` at a pair of K-flat complexes, and undo the resolution since tensoring with `E` preserves quasi-isomorphisms. Forward direction: take a K-flat resolution `P` with flat terms; the case `M = R` shows that `P` has no cohomology below `a`, vanishing in degree `a − 1` makes the degree-`a` opcycles flat, and the truncation `τ^{≥a} P` is then K-flat (its kernel is bounded above with flat terms) with flat terms and represents `K`. The converse is immediate, since the termwise tensors of `E` vanish below `a`.

## Watch for

- Tor amplitude in `[a, ∞]` is written out as the vanishing condition above, not through `HasTorAmplitude`, which takes a finite interval.
- `E` has no upper bound, and K-flatness is a separate requirement on the representative, not derived from its flat terms and lower bound.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYL](https://stacks.math.columbia.edu/tag/0BYL) | `hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.9 | `hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical` | ring case, one-sided |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/KFlatRepresentative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
