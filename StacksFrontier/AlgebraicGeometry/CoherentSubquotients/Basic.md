# Quasi-coherent submodules and quotients of coherent modules

Module `StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme, `isCoherent_of_epi` proves that a quasi-coherent quotient of a coherent module is coherent. The finite local generating families of the source map to finite local generating families of the quotient, since restriction preserves the epimorphism. A finite-type quasi-coherent module is coherent.

`isCoherent_of_mono` proves that a quasi-coherent submodule of a coherent module is coherent. On each affine open the corresponding module of sections embeds in a finite module over a Noetherian ring and is therefore finite. The affine condition (4) of Tag 01XZ, through the imported `coherent_tfae`, then gives coherence. Both results carry Tag 01Y1; in both the submodule or quotient is assumed quasi-coherent.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y1](https://stacks.math.columbia.edu/tag/01Y1) | `isCoherent_of_epi` | quasi_coherent_quotient |
| [01Y1](https://stacks.math.columbia.edu/tag/01Y1) | `isCoherent_of_mono` | quasi_coherent_submodule |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.6.4 | `isCoherent_of_epi` | quotient, B = O_X |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentSubquotients/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
