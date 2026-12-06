# Cohomological δ-functors

Module `StacksCore.CategoryTheory.Abelian.DeltaFunctor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

For preadditive categories `A` and `B`, a `CategoryTheory.DeltaFunctor A B` consists of additive functors `Fⁿ : A ⥤ B` for `n ≥ 0`. For each short exact sequence `0 → X₁ → X₂ → X₃ → 0` in `A`, there are natural connecting maps `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)`. Exactness of the long sequence is stated at the three successive middle terms `Fⁿ(X₂)`, `Fⁿ(X₃)` and `Fⁿ⁺¹(X₁)`, together with monicity of `F⁰(X₁) ⟶ F⁰(X₂)`.

The connecting map is epic when its successor is zero (`DeltaFunctor.epi_δ_of_map_f_eq_zero`), and monic when its predecessor is zero (`DeltaFunctor.mono_δ_of_map_g_eq_zero`). Both follow from exactness of the respective three-term sequence. If `B` is balanced and the successor is zero, `DeltaFunctor.δIsCokernel` makes the connecting map a cokernel of its predecessor, using epicness and the preceding exactness relation.

A `DeltaFunctor.Hom` is a family of natural transformations `Fⁿ ⟶ Gⁿ` commuting with the connecting maps. Identities and composition are degreewise. `DeltaFunctor.IsUniversal` means that every natural transformation `F⁰ ⟶ G⁰`, for any target δ-functor `G`, has a unique extension to a morphism of δ-functors. `DeltaFunctor.IsUniversal.lift` chooses that extension, and `DeltaFunctor.IsUniversal.hom_ext_zero` uses uniqueness to identify morphisms agreeing in degree zero.

## Watch for

Only preadditivity, not abelianness, is built into these definitions. The connecting maps are data only for short exact sequences.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [010Q](https://stacks.math.columbia.edu/tag/010Q) | `DeltaFunctor` | cohomological δ-functor: additive `Fⁿ`, long exact sequence, natural `δ` |
| [010R](https://stacks.math.columbia.edu/tag/010R) | `Hom` | morphism of δ-functors: `tⁿ : Fⁿ ⟶ Gⁿ` commuting with the `δ` |
| [010S](https://stacks.math.columbia.edu/tag/010S) | `IsUniversal` | universal δ-functor: every `t : F⁰ ⟶ G⁰` extends uniquely to `F ⟶ G` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Abelian/DeltaFunctor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 43 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.DeltaFunctor.Hom.naturality`, `CategoryTheory.DeltaFunctor.Hom.naturality_assoc`, `CategoryTheory.DeltaFunctor.IsUniversal.eq_lift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
