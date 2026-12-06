# Openness of the spectrum map of a flat finitely presented algebra

Module `StacksFrontier.RingTheory.Spectrum.Prime.Specialization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation`: for a flat `R`-algebra `S` of finite presentation, the map `PrimeSpectrum.comap (algebraMap R S) : Spec S → Spec R` is open. It is Mathlib's `PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation` (Stacks 00I1, a finitely presented ring map with going down induces an open map on spectra), with going down obtained from flatness.

The file's module docstrings also describe going up and going down and their composition, their characterisation by lifting of specializations, closedness and openness of maps on spectra, and the openness of `Spec (A ⊗[k] B) → Spec A`; the file proves none of these.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.10.4 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | b) ⇒ a), special case |
| EGA | IV 11.3.1 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | special case |
| SGA | 1 IV 6.6 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | affine case with F = O_X |
| SGA | 1 VIII 4.9 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | special case |
| SGA | 3 V 10.1.1 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | Remark b), special case |
| SGA | 3 V 4.1.1 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | Openness clause |
| SGA | 3 VIA 2.1.3 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | partial |
| SGA | 3 X 5.4 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | special case |
| SGA | 3 XVI 2.1 | `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 1 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
