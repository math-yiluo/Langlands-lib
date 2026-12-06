# Relative finite presentation on a finite principal cover

Module `StacksFrontier.Algebra.Module.FinitePresentationRel.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → A` be a finite type map of commutative rings and `M` an `A`-module. If a family `f : ι → A` indexed by a finite type generates the unit ideal of `A`, `Module.finitePresentationRel_iff_of_span_eq_top` proves that `M` is finitely presented relative to `R` if and only if every `LocalizedModule.Away (f i) M` is finitely presented relative to `R` as a module over `Localization.Away (f i)`. The base ring `R` is the same in the local and global conditions.

`Module.finitePresentationRel_localizedAway` gives one direction for any ring map `R → A`, of finite type or not, and any `g : A`: `Localization.Away g` is a finitely presented `A`-algebra, so the relative base-change result `finitelyPresentedRelative_baseChange` applies, and `LocalizedModule.equivTensorProduct` identifies `Localization.Away g ⊗[A] M` with `LocalizedModule.Away g M`.

For the converse, write `1 = ∑ g i * f i` and add to a polynomial presentation of `A` variables `u_i` and `v_i` sent to `f i` and `g i`. Dividing by `∑ u_i v_i - 1` gives a finitely presented `R`-algebra `P` with a surjection `π : P → A` such that the images `y i` of the `u_i` generate the unit ideal of `P` and `π (y i) = f i`. Each `Localization.Away (y i)` is a finitely presented `R`-algebra surjecting onto `Localization.Away (f i)`, so `Module.FinitePresentationRel.allFPCovers_of_finitePresentationRel` makes the localized module finitely presented over it. `Module.FinitePresentationRel.finitePresentation_compHom_of_localizationSpan`, for any ring map `π : P → A` and finite family `s` generating the unit ideal of `P`, deduces that `M` is finitely presented over `P` from these local statements: it identifies the localizations of `M` at `s i` and at `π (s i)` and applies `Module.FinitePresentation.of_localizationSpan`. Finally, finite presentation ascends along a presentation of `P` with finitely generated kernel.

The module docstring also announces Tag 065A, for a base that is itself a localization `R_f` with the conclusion relative to `R`; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [065D](https://stacks.math.columbia.edu/tag/065D) | `finitePresentationRel_iff_of_span_eq_top` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/FinitePresentationRel/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.finitePresentationRel_away_of_away`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
