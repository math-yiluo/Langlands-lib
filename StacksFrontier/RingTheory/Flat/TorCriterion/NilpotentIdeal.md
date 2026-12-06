# Tor vanishing and flatness modulo ideal powers

Module `StacksFrontier.RingTheory.Flat.TorCriterion.NilpotentIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be an ideal in a commutative ring R and M an R-module such that M/IM is flat over R/I and Tor₁ over R of (R/I, M) vanishes.

- `tor1_vanishes_of_annihilated` gives Tor₁ vanishing on (N, M) for every N annihilated by a power Iᵐ.
- `flat_quotient_pow` gives flatness of M/IⁿM over R/Iⁿ for every n ≥ 1.

For the first, the proof inducts on m using the submodule IN and the quotient N/IN: the quotient is annihilated by I and handled by `tor1_vanishes_of_smul_eq_bot`, and vanishing extends over the short exact sequence. For the second, `flat_quotient_of_tor1_vanishes` turns vanishing on every module annihilated by an ideal J into flatness of M/JM over R/J, testing injectivity on submodules of R/J with `rTensor_subtype_injective_of_tor1_vanishes` (Tor₁(Fr/P, M) = 0 makes P ⊗ M → Fr ⊗ M injective; its homological step is `Stacks.Flatness.TorCriterion.rTensor_subtype_injective_of_tor0_homologyMap_mono`).

The Tor hypotheses use `Tor1Vanishes`, which places the ring and the modules in a common universe. The module docstring also announces flatness of M when I is nilpotent and a Tor₁ criterion for flatness over R; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [051C](https://stacks.math.columbia.edu/tag/051C) | `tor1_vanishes_of_annihilated` | (2) |
| [051C](https://stacks.math.columbia.edu/tag/051C) | `flat_quotient_pow` | (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.1.1 | `flat_quotient_of_tor1_vanishes` | Implication c) ⇒ a) |
| SGA | 1 IV 5.2 | `flat_quotient_of_tor1_vanishes` | (i), special case |
| SGA | 1 IV 5.3 | `flat_quotient_of_tor1_vanishes` | (iii) |
| SGA | 1 IV 5.4 | `flat_quotient_of_tor1_vanishes` |  |
| SGA | 1 IV 5.3 | `tor1_vanishes_of_annihilated` | => (iii) |
| SGA | 1 IV 5.2 | `tor1_vanishes_of_annihilated` | (ii) ⇒ (i), special case |
| SGA | 3 VIB 12.7 | `tor1_vanishes_of_annihilated` | partial |
| EGA | 0 10.2.1 | `flat_quotient_pow` | (b) ⇒ (d) |
| EGA | 0 10.2.2 | `flat_quotient_pow` | b ⇒ d |
| SGA | 1 IV 5.5 | `flat_quotient_pow` | more general |
| SGA | 1 IV 5.6 | `flat_quotient_pow` | (ii)⇒(iv) |
| SGA | 3 VIB 12.7 | `flat_quotient_pow` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/TorCriterion/NilpotentIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `flat_of_nilpotent`, `flat_of_tor1_quotient_vanishes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 12 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 11 others belong to declarations left out.
