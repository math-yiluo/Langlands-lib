# A local fibre criterion for syntomic neighborhoods

Module `StacksFrontier.RingTheory.Syntomic.SyntomicAt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative `R`-algebra `S` and a prime 𝔮 of `S` lying over a prime 𝔭 of `R`, `Algebra.exists_notMem_syntomic_tfae` proves that the following are equivalent, with a possibly different `g ∉ 𝔮` in each condition:

1. `S_g` is syntomic over `R`.
2. `S_g` is a relative global complete intersection over `R`.
3. `S_g` is of finite presentation over `R`, the local map `R_𝔭 → S_𝔮` is flat, and `κ(𝔭) ⊗_R S_𝔮` is a complete intersection over `κ(𝔭)`.

For a syntomic algebra, `Algebra.Syntomic.flat_localization_and_isCompleteIntersection_fiber` gives flatness of `S_𝔮` over `R` and the fibre condition: the fibre of `S_𝔮` is the local ring of the fibre of `S` at the corresponding prime (`Ideal.Fiber.isLocalization_atPrime`). Flatness over `R_𝔭` is compared with flatness over `R` by `Localization.AtPrime.flat_localRingHom_iff`. A relative global complete intersection is syntomic by the result of the file it imports.

`Algebra.exists_notMem_isRelativeGlobalCompleteIntersection_of_flat` is the local form of (3) ⟹ (2) for `S` of finite presentation: a regular sequence generating the kernel in the localized polynomial fibre is lifted to relations in the kernel of a finite presentation, a Nakayama argument (`Algebra.Presentation.exists_notMem_mul_relation_mem`) shows that they generate it after inverting one more element, and `Algebra.Generators.relativeDimensionAt_add_length_eq` gives the expected relative dimension. For the equivalence this is applied to `S_g`, and `Algebra.StacksIsRelativeGlobalCompleteIntersection.exists_notMem_of_localizationAway` and `Localization.AtPrime.algEquivMapAway` rewrite localizations of `S_g` as localizations of `S`. The finite-presentation clause concerns `S_g`, not `S`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00SY](https://stacks.math.columbia.edu/tag/00SY) | `Algebra.exists_notMem_syntomic_tfae` | The principal localization `S_g` is `Localization.Away g`, the local ring map `R_𝔭 → S_𝔮` is `Localization.localRingHom` for the lying-over relation, and `S_𝔮/𝔭S_𝔮` is the fibre `𝔭.Fiber S_𝔮 = κ(𝔭) ⊗_R S_𝔮`, canonically a `κ(𝔭)`-algebra, which is `S_𝔮/𝔭S_𝔮` because `S_𝔮` is an `R_𝔭`-algebra. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Syntomic/SyntomicAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsRelativeGlobalCompleteIntersection.exists_notMem_of_localizationAway` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.exists_notMem_of_localizationAway` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
