# Global dimension bounds from maximal localizations

Module `StacksFrontier.RingTheory.GlobalDimension.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative Noetherian ring `R` and `n : ℕ`, `Ring.forall_hasProjectiveDimensionLE_iff_forall_isLocalization_maximal` (also `Stacks.GlobalDimension.LocalGlobal.solution`) shows that every `R`-module has projective dimension at most `n` if and only if, for every maximal ideal `𝔪`, every module over the localization `Rₘ 𝔪` has projective dimension at most `n`. The localizations are given as a family `Rₘ 𝔪` with `IsLocalization.AtPrime (Rₘ 𝔪) 𝔪`, all in one universe `v`; `R`-modules are taken in the universe of `R`, `Rₘ 𝔪`-modules in `v`.

The proof passes between uniform projective and injective dimension bounds through vanishing of `Ext`; by Baer's criterion a bound on the cyclic modules `A ⧸ I` bounds all injective dimensions, which also carries a bound across ring isomorphisms and changes of universe. In the forward direction a module over a localization is its own localization, so its projective dimension is bounded (Stacks 00O8), and the bound is moved to the given model `Rₘ 𝔪`. In the converse the local bounds give local injective bounds, and Mathlib's local–global principle for injective dimension bounds the injective dimension of every `R`-module, hence every projective dimension.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00O9](https://stacks.math.columbia.edu/tag/00O9) | `Ring.forall_hasProjectiveDimensionLE_iff_forall_isLocalization_maximal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.2.8 | `forall_hasInjectiveDimensionLE_of_forall_quotient` | (a') ⇒ (b) |
| EGA | 0 17.2.8 | `hasProjectiveDimensionLE_of_forall_hasInjectiveDimensionLE` | (b) ⇒ (a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GlobalDimension/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
