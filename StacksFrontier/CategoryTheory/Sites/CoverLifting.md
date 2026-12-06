# Adjoints and preservation for restriction of sheaves

Module `StacksFrontier.CategoryTheory.Sites.CoverLifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous functor of sites, assuming left Kan extensions along its opposite functor exist and sheaves on the target site have weak sheafification, `sheafAdjunctionLowerShriek` gives the left adjoint to restriction on sheaves. It is left Kan extension along the opposite functor followed by sheafification. Therefore restriction preserves limits (`preservesLimits_sheafPushforwardContinuous`).

When the functor is also cocontinuous, with weak sheafification on the source site and pointwise right Kan extensions along the opposite functor, restriction has the cocontinuous pushforward as right adjoint, and so preserves colimits by `preservesColimits_sheafPushforwardContinuous`. The module docstring announces further results on the sheaf pullback along a cocontinuous functor (its adjunction and exactness, its comparison with restriction, and formulas when the functor has a right adjoint); they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00XR](https://stacks.math.columbia.edu/tag/00XR) | `preservesColimits_sheafPushforwardContinuous` | (3) |
| [00XR](https://stacks.math.columbia.edu/tag/00XR) | `sheafAdjunctionLowerShriek` | (2) |
| [00XR](https://stacks.math.columbia.edu/tag/00XR) | `preservesLimits_sheafPushforwardContinuous` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 2.6 | `preservesColimits_sheafPushforwardContinuous` | u* commutes w/ colimits |
| SGA | 4 III 2.3 | `preservesColimits_sheafPushforwardContinuous` | continuous u; colimits |
| SGA | 4 IV 4.6.1 | `preservesColimits_sheafPushforwardContinuous` | f^* commutes with colim |
| SGA | 4 III 1.3 | `sheafAdjunctionLowerShriek` | 1) |
| SGA | 4 IV 4.9.1 | `sheafAdjunctionLowerShriek` | left adjoint f^s ⊣ f_s |
| SGA | 4 IV 4.7.4 | `sheafAdjunctionLowerShriek` | sufficiency: F_! exists |
| SGA | 4 IV 4.6.1 | `sheafAdjunctionLowerShriek` | left adjoint f_! |
| SGA | 4 IV 4.7 | `sheafAdjunctionLowerShriek` | f̃_! ⊣ f̃^* |
| SGA | 4 III 5.3 | `sheafAdjunctionLowerShriek` | more general |
| SGA | 4 III 2.6 | `preservesLimits_sheafPushforwardContinuous` | u* commutes w/ limits |
| SGA | 4 IV 4.6.1 | `preservesLimits_sheafPushforwardContinuous` | f^* commutes with lim |
| SGA | 4 IV 4.7 | `preservesLimits_sheafPushforwardContinuous` | f also continuous |
| SGA | 4 IV 3.1.2 | `preservesLimits_sheafPushforwardContinuous` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/CoverLifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 3 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
