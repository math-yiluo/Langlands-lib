# Projective immersions from an ample invertible module

Module `StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Ample`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be locally of finite type and L an ample invertible module on X. `exists_immersion_projectiveSpaceOver_of_isAmple` (Tag 01VS) gives d₀ ≥ 1 such that for each d ≥ d₀ there is an immersion i : X → ℙⁿ_S over S, for some n, with L^⊗d ≅ i^*𝒪(1). The conclusion is an immersion, not a closed immersion in general.

`eventuallyGeneratesStalksPowers_of_isAmple`: in every sufficiently high degree, a finite family of global sections of L^⊗d generates every stalk (clause (7) of Tag 01Q3 at the structure sheaf). Ampleness gives eventual generation of the tensor powers by epimorphisms from finite free modules, which is converted to generation on stalks; this is the remaining hypothesis of `Stacks.ProductFamilyRatio.exists_immersion_projectiveSpaceOver_of_isAmple`, which then yields the main theorem. The module docstring also lists a lemma giving `ImmersionTwistGap` from ampleness, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VS](https://stacks.math.columbia.edu/tag/01VS) | `exists_immersion_projectiveSpaceOver_of_isAmple` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.5.8 | `eventuallyGeneratesStalksPowers_of_isAmple` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkwiseGeneration/Ample.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StalkwiseGeneration.immersionTwistGap_of_isAmple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
