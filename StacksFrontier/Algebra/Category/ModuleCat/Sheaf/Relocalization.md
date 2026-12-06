# Restriction along a continuous functor preserves limits

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Relocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous functor F : (C,J) → (D,K) of sites, restriction sends A-valued sheaves on (D,K) to those on (C,J) by precomposition with Fᵒᵖ on presheaves. The instance `CategoryTheory.Functor.stacks_preservesLimitsOfShape_sheafPushforwardContinuous` gives preservation of limits of any shape T for which A has limits. Precomposition preserves the pointwise limits of presheaves, and inclusion of sheaves into presheaves creates and hence reflects the required limits.

If A has finite limits, `stacks_preservesFiniteLimits_sheafPushforwardContinuous` gives left exactness. This is the left-exactness ingredient of relocalization; no sheafification or construction of the full morphism of topoi is part of the proof. The module docstring writes the names of both instances without their leading "stacks_".

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04J4](https://stacks.math.columbia.edu/tag/04J4) | `stacks_preservesFiniteLimits_sheafPushforwardContinuous` | left exactness of relocalization |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 1.8 | `stacks_preservesFiniteLimits_sheafPushforwardContinuous` | partial |
| SGA | 4½ Arcata 2.3.3 | `stacks_preservesFiniteLimits_sheafPushforwardContinuous` | more general |
| SGA | 7 VI 3.1(a) | `stacks_preservesFiniteLimits_sheafPushforwardContinuous` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Relocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.preservesFiniteLimits_sheafPushforwardContinuous` is `CategoryTheory.Functor.stacks_preservesFiniteLimits_sheafPushforwardContinuous` here; `CategoryTheory.Functor.preservesLimitsOfShape_sheafPushforwardContinuous` is `CategoryTheory.Functor.stacks_preservesLimitsOfShape_sheafPushforwardContinuous` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
