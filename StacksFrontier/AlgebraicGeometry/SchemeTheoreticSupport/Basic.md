# The annihilator and scheme-theoretic support of a coherent module

Module `StacksFrontier.AlgebraicGeometry.SchemeTheoreticSupport.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a coherent module F on a locally Noetherian scheme, `annihilatorIdeal` defines the ideal sheaf whose ideal on an affine open U is the annihilator of Γ(F, U) (`ideal_annihilatorIdeal`, which holds by definition). The compatibility with basic opens, `annihilator_map_basicOpen`, holds because sections over a basic open are a localization and the annihilator of a finite module extends along a flat map to the annihilator of the base change. By `annihilatorIdeal_smul_eq_zero`, sections killed by the comorphism of the closed immersion act by zero on sections of F; a coherent descent result proved elsewhere then gives `exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal`: F is the direct image of a coherent module on the closed subscheme cut out by this ideal (Tag 02OM).

`supp_eq_support_annihilatorIdeal`: the underlying support of F equals the support of the annihilator ideal sheaf, because on each affine open the support of the finite module of sections is the zero locus of its annihilator.

The file does not state that the annihilator ideal sheaf is coherent. The module docstring also announces that the descended module has full support and a statement on embedded points; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OM](https://stacks.math.columbia.edu/tag/02OM) | `annihilatorIdeal` | the ideal sheaf cutting out the support |
| [02OM](https://stacks.math.columbia.edu/tag/02OM) | `exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal` | existence of the coherent module on the support |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.6.16 | `annihilatorIdeal` |  |
| EGA | IV 4.6.18 | `annihilatorIdeal` |  |
| SGA | 4 XVII 6.3.4 | `annihilatorIdeal` | special case |
| SGA | 2 III 1.2 | `mem_zeroLocus_annihilator_iff` | special case |
| EGA | III 4.1.10 | `supp_eq_support_annihilatorIdeal` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeTheoreticSupport/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 8 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.associatedPrime_mem_iff_stacks`, `AlgebraicGeometry.exists_isCoherent_pushforward_iso_of_hasNoEmbeddedAssociatedPoints`, `AlgebraicGeometry.hasNoEmbeddedPoints_subscheme_annihilatorIdeal`, `AlgebraicGeometry.sections_hasNoEmbeddedAssociatedPrimes`, `AlgebraicGeometry.supp_eq_univ_of_pushforward_iso_annihilatorIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
