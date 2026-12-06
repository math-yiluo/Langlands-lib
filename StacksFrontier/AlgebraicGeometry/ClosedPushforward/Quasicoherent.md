# Essential image of closed pushforward on quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.ClosedPushforward.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion `i : Z ⟶ X`, `pushforwardQcoh_essImage_iff` (Tag 01QY) characterizes the quasi-coherent modules on `X` that are pushforwards of quasi-coherent modules on `Z`: every section of the kernel of the comorphism must annihilate every module section over the same open.

The forward implication is the essential-image criterion for arbitrary module sheaves. Conversely, the criterion makes the unit `G → i_*i^*G` invertible and the pullback of the quasi-coherent module `G` is quasi-coherent. This proves the essential-image assertion. The module docstring also announces exactness and full faithfulness of the quasi-coherent pushforward; they are not stated in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01QY](https://stacks.math.columbia.edu/tag/01QY) | `pushforwardQcoh_essImage_iff` | essential image |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedPushforward/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.fullyFaithfulPushforwardQcoh`, `Stacks.ClosedImmersion.preservesFiniteColimits_pushforwardQcoh`, `Stacks.ClosedImmersion.preservesFiniteLimits_pushforwardQcoh`, `Stacks.ClosedImmersion.pushforwardQcoh_exact`, `Stacks.ClosedImmersion.pushforwardQcoh_faithful`, `Stacks.ClosedImmersion.pushforwardQcoh_full`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
