# Vanishing of local cohomology below depth

Module `StacksFrontier.RingTheory.Dualizing.LocalCohomologyNoetherian.Depth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative Noetherian ring `R`, an ideal `I`, and a finite `R`-module `M` (in universe `max u v`) with `I M ≠ M`, `subsingleton_localCohomologyWithSupportIn_of_lt_depth` proves `H^i_{V(I)}(M[0]) = 0` for natural numbers `i` strictly below the `I`-depth `Module.stacksDepth R I M`, an element of `ℕ∞`.

The proof shrinks `M` to the ring universe and preserves the depth and `I M ≠ M` conditions. In this universe every `Ext^i_R(R/Iⁿ, M)` vanishes by the depth bound, so their colimit, which computes local cohomology, is zero. The universe comparison transports this vanishing back to the original module. See [Stacks 0954](https://stacks.math.columbia.edu/tag/0954).

The module docstring also announces injectivity of the transition maps of `n ↦ Ext^d(R/Iⁿ, M)` in the degree equal to the depth; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AVZ](https://stacks.math.columbia.edu/tag/0AVZ) | `Module.depth_eq_sInf_nontrivial_ext` | equality of depth and the first nonzero Ext degree |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XII 1.5 | `subsingleton_localCohomologyWithSupportIn_of_lt_depth` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalCohomologyNoetherian/Depth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.extPowers_map_succ_apply`, `Stacks.LocalCohomology.extPowers_map_succ_injective_of_depth`, `Stacks.LocalCohomology.ext_precomp_quotientPowerSucc_injective`, `Stacks.LocalCohomology.le_annihilator_ker_quotientPowerSucc`, `Stacks.LocalCohomology.quotientPowerSucc_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
