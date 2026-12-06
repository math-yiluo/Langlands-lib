# Irreducibility of the source from dense irreducible fibres

Module `StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`irreducibleSpace_of_isOpenMap_dense_irreducible_fibres`: let `f : X → Y` be an open map to an irreducible topological space. If the fibres `{x // f x = y}` are irreducible for `y` in a dense set `D ⊆ Y`, then `X` is irreducible. Nonemptiness comes from a point of `D`, whose fibre is nonempty. For preirreducibility, two nonempty opens of `X` have nonempty open images, which meet in `Y` since `Y` is irreducible; their intersection meets `D` at some `y₀`, and the two opens cut nonempty opens of the fibre over `y₀`, which meet because that fibre is irreducible.

`irreducibleSpace_primeSpectrum_of_isOpenMap_comap` (Stacks 00I6, general form) applies this to `PrimeSpectrum.comap (algebraMap R S)` for an `R`-algebra `S` with `Spec R` irreducible and the map on spectra open. `irreducibleSpace_primeSpectrum_of_flat_finitePresentation` (Stacks 00I6) obtains openness from flatness and finite presentation by `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation`. The fibres are the topological fibres of the map on spectra.

The last module docstring of the file describes Stacks 00I7, on tensor products over a separably closed field; the file does not prove it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00I6](https://stacks.math.columbia.edu/tag/00I6) | `irreducibleSpace_primeSpectrum_of_isOpenMap_comap` | general form |
| [00I6](https://stacks.math.columbia.edu/tag/00I6) | `irreducibleSpace_primeSpectrum_of_flat_finitePresentation` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.3.5 | `irreducibleSpace_of_isOpenMap_dense_irreducible_fibres` | (iii), special case |
| EGA | IV 4.4.2 | `irreducibleSpace_of_isOpenMap_dense_irreducible_fibres` | irreducibility clause |
| EGA | IV 2.3.5 | `irreducibleSpace_primeSpectrum_of_isOpenMap_comap` | (iii), special case |
| EGA | IV 4.4.2 | `irreducibleSpace_primeSpectrum_of_isOpenMap_comap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Spectrum/Prime/IrreducibleFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 5 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
