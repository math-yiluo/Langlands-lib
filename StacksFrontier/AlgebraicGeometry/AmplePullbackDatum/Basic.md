# Eventual ampleness after twisting by a pullback

Module `StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be a morphism of schemes, `L` an invertible `𝒪_X`-module ample relative to `f`, and `M` an ample invertible `𝒪_S`-module. `eventualAffineDatum` proves the pointwise datum `Stacks.AmplePullbackPart1.EventualAffineDatum f L M` with no further hypothesis: through each point of `X` there are an affine open `V` and a threshold `e` such that for every `a ≥ e` the same `V` is the nonvanishing open of a global section of `L^⊗k ⊗ (f^*M)^⊗(ak)` for some `k ≥ 1`.

The proof chooses a section `t` of a positive power `M^⊗m` with `S_t` affine through the image point, over whose preimage `W` the restriction of `L` is ample. `exists_pos_section_affine_nonvanishingOpenOn` gives a section of a positive power of `L` over `W` with affine nonvanishing open `V` through the point; its `m`-th power has the same nonvanishing open and is extended to a global section after twisting by a power of `f^*M` (a module form of Tag 01PW, from another file). Tensoring with further powers of the pulled-back section `f^*t` cuts the nonvanishing locus down to `V` and adjusts the exponent; `splitIso` regroups the tensor factors.

`exists_threshold_isAmple` is part (1) of Tag 0892: there is `n` with `L ⊗ f^*(M^⊗a)` ample for every `a ≥ n`. It applies `Stacks.AmplePullbackPart1.exists_threshold_isAmple`, which takes a finite subcover of the opens `V`, with quasi-compactness of `X` deduced from the two ampleness hypotheses and with `eventualAffineDatum`. The module docstring also lists a uniform form of the datum; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0892](https://stacks.math.columbia.edu/tag/0892) | `exists_threshold_isAmple` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePullbackDatum/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmplePullbackDatum.eventualAffineDatumUniform`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
