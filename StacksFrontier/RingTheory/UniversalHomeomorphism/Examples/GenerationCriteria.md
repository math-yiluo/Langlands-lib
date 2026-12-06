# A power-and-multiple criterion for a universal homeomorphism

Module `StacksFrontier.RingTheory.UniversalHomeomorphism.Examples.GenerationCriteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a prime `p` and a ring map `R → S` of commutative rings whose kernel lies in the nilradical of `R`, and suppose `S` is generated as an `R`-algebra by the elements `x` for which, for some `n > 0`, both `x ^ p ^ n` and `p ^ n • x` are in the image of `R`. `PrimeSpectrum.isHomeomorph_comap_and_isPurelyInseparable_and_baseChange_of_adjoin_pow_eq_top` proves that `Spec S → Spec R` is a homeomorphism; that every induced residue field map `κ(𝔭) → κ(𝔮)` is surjective, or `κ(𝔮)` has characteristic `p` and the map is purely inseparable; and that for every pushout square of `R`-algebras completing `R → S` by `R' → S'` (in arbitrary universes) the map `R' → S'` again has kernel in the nilradical and satisfies the same generation condition.

The proof shows that the set of such `x` is closed under the ring operations and contains the image of `R`, so it is all of `S`; every element of `S` then has a power in the image of `R`, which with the kernel condition gives the homeomorphism. The residue fields are treated through their generation by the image of the ring. In the pushout the kernel condition follows from surjectivity on spectra, which is stable under base change.

`RingHom.isPurelyInseparable_of_surjective`: a surjective ring map is purely inseparable. `RingHom.isPurelyInseparable_congr`: pure inseparability of a map of fields is unchanged by composing with isomorphisms on either side.

The module docstring also announces two further generation criteria (by powers of `T − x`, and by squares and cubes); they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BRA](https://stacks.math.columbia.edu/tag/0BRA) | `isHomeomorph_comap_and_isPurelyInseparable_and_baseChange_of_adjoin_pow_eq_top` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/GenerationCriteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 19 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
