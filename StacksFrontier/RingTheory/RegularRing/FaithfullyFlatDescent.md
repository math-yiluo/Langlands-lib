# Faithfully flat descent of regularity

Module `StacksFrontier.RingTheory.RegularRing.FaithfullyFlatDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Regularity descends from a regular commutative ring S to a commutative ring R along a faithfully flat map R → S.

`IsRegularRing.stacks_of_faithfullyFlat` takes an `Algebra R S` structure with `Module.FaithfullyFlat R S` and `IsRegularRing S`, and yields `IsRegularRing R`. The theorem wraps `Stacks.RegularRing.FlatDescent.solution`. The rings can live in independent universes, and Noetherianness of R is part of the conclusion.

The private lemma `IsNoetherianRing.of_faithfullyFlat` descends Noetherianness from S by applying module descent to R and identifying `S ⊗[R] R` with S. Faithful flatness then supplies a prime 𝔮 of S over each prime 𝔭 of R, and regularity descends along the induced flat local map from the localization of R at 𝔭 to that of S at 𝔮.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07NG](https://stacks.math.columbia.edu/tag/07NG) | `IsRegularRing.stacks_of_faithfullyFlat` | The source's "regular ring" is Mathlib's class `IsRegularRing` (Definition 00OD), which already includes Noetherianness, so the Noetherianness of `R` that the source derives from Lemma 033E is part of the conclusion; the ring map `R → S` is an `Algebra R S` instance and its faithful flatness is `Module.FaithfullyFlat R S`, equal to `(algebraMap R S).FaithfullyFlat` by `RingHom.faithfullyFlat_algebraMap_iff`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.5.2 | `IsNoetherianRing.of_faithfullyFlat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RegularRing/FaithfullyFlatDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsRegularRing.of_faithfullyFlat` is `IsRegularRing.stacks_of_faithfullyFlat` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
