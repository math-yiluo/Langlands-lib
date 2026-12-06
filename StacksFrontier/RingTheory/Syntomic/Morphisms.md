# Composition of syntomic algebras and complete intersection presentations

Module `StacksFrontier.RingTheory.Syntomic.Morphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scalar tower of commutative rings `R → S → S'` and presentations `S = R[x₁, …, xₙ]∕(f₁, …, f_c)` and `S' = S[y₁, …, y_m]∕(h₁, …, h_d)` that are relative global complete intersections, `Algebra.Presentation.isRelativeGlobalCompleteIntersection_comp` shows that the composite presentation `Q.comp P`, which adjoins the second generators and lifts the second relations, is one too, the numbers of generators and relations adding. In each nonempty fibre, `ringKrullDim_le_add_of_ringKrullDim_fiber_le` (dim B ≤ a + b for a map A → B of Noetherian rings with dim A ≤ a and all fibre rings of dimension at most b, Lemma 00OM at every prime) gives the upper bound, the fibres of the base change being bounded through invariance of relative dimension under base change; the inequality between numbers of generators and dimension plus number of relations gives the lower bound. `Algebra.StacksIsRelativeGlobalCompleteIntersection.comp` is the corresponding statement for the class.

`Algebra.Syntomic.exists_notMem_isRelativeGlobalCompleteIntersection`: for a syntomic `R`-algebra `S` and a prime 𝔮 of `S` there is `g ∉ 𝔮` with `S_g` a relative global complete intersection over `R`. Conversely `Algebra.Syntomic.of_span_eq_top_of_isRelativeGlobalCompleteIntersection` deduces that `S` is syntomic from a set `s` spanning the unit ideal with every `S_g`, `g ∈ s`, a relative global complete intersection: flatness and finite presentation are local, and `Ideal.Fiber.awayAlgEquiv` identifies the fibre of `S_g` with a principal localization of the fibre of `S`. `Algebra.Syntomic.comp` uses both facts for two successive syntomic maps: at a maximal ideal of `S'` it shrinks `S'` and `S` to relative global complete intersections, base changes, composes, and rewrites the successive localizations as one principal localization.

The module docstring also announces Lemmas 00SU, 00T0 and 07BT; their results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SZ](https://stacks.math.columbia.edu/tag/00SZ) | `Algebra.StacksIsRelativeGlobalCompleteIntersection.comp` | (2). Stated for the class `Algebra.IsRelativeGlobalCompleteIntersection` along a scalar tower `R → S → S'`; the composite presentation is `Algebra.Presentation.isRelativeGlobalCompleteIntersection_comp`. |
| [00SZ](https://stacks.math.columbia.edu/tag/00SZ) | `Algebra.Syntomic.comp` | (1). Stated for the class `Algebra.Syntomic` along a scalar tower `R → S → S'`. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Syntomic/Morphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 17 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsRelativeGlobalCompleteIntersection.comp` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.comp` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
