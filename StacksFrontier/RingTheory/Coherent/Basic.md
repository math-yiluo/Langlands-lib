# Coherent modules and rings

Module `StacksFrontier.RingTheory.Coherent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A module is coherent if it is finite and every finitely generated submodule is finitely presented. A ring is coherent if its regular left module is coherent. The theorem `isCoherentRing_of_isNoetherianRing` follows because finite modules over a left Noetherian ring are finitely presented.

The module docstring also announces closure properties of coherent modules (submodules, kernels, cokernels, two out of three) and characterizations of coherent modules and rings by finite presentation; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05CV](https://stacks.math.columbia.edu/tag/05CV) | `Module.IsCoherent` | (1) coherent module: finite, every f.g. submodule finitely presented |
| [05CV](https://stacks.math.columbia.edu/tag/05CV) | `IsCoherentRing` | (2) coherent ring: coherent as a module over itself |
| [05CY](https://stacks.math.columbia.edu/tag/05CY) | `isCoherentRing_of_isNoetherianRing` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 3.1 | `Module.IsCoherent` | special case |
| SGA | 6 IV 2.1 | `Module.IsCoherent` | special case |
| EGA | 0 5.3.7 | `IsCoherentRing` | special case |
| SGA | 6 I 3.6 | `isCoherentRing_of_isNoetherianRing` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Coherent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 8 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 18 others belong to declarations left out.
