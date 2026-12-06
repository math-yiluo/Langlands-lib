# Quasi-coherence is local on a covering family

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C, J)` and `M` a sheaf of `R`-modules. Quasi-coherence of `M` is equivalent to quasi-coherence of its restrictions to the slices of some covering family, and to the existence of a covering family on whose slices the restrictions have global presentations.

## Main results

- `Stacks.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_isQuasicoherentOnSite'`: `M` is quasi-coherent iff there are `I : Type u` and `U : I → C` with `J.CoversTop U` and each `M.over (U i)` quasi-coherent.
- `isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation`: the same with each `M.over (U i)` having a global presentation.
- `isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation'` and the quasi-coherent-restriction equivalence allow the module universe `t` to be independent of the ring universe `w`. The unprimed global-presentation equivalence specializes to `t = w`.
- `isQuasicoherent_over`: quasi-coherence passes to the restriction `M.over U` to any slice, with independent universes.
- `hasGlobalPresentation_map`: a global presentation of `M` gives one of `F₀.obj M`, given a functor `F` at the raised universe `max u v w t` preserving colimits and zero morphisms, and isomorphisms `η₁`, `ηM` from `F` of the raised structure sheaf and of the raised `M` to the raised structure sheaf and the raised `F₀.obj M`.
- `hasGlobalPresentation_overMap`: for `f : X ⟶ Y`, a global presentation of `M.over Y` gives one of `M.over X`.
- `overFunctor_preservesColimits`: restriction to a slice preserves colimits, for modules in the universe `max u v w t`; `pushforwardUliftIso` says that pushforward commutes with raising the universe of sections.

## Proof

A global presentation is a cokernel of a map between coproducts of copies of the structure sheaf, so it is transported by colimit-preserving functors. Restriction along `X ⟶ Y` is `overFunctor` followed by the comparison of the iterated slice with the slice over `X`; `overFunctor` preserves colimits because restriction of the underlying sheaves of abelian groups is a left adjoint and the forgetful functor to them reflects colimits; private lemmas move presentations along `Over.iteratedSliceEquiv`.

For descent, combine covers on the slices with the covering family for the site. A morphism in the resulting covering sieve has source admitting a presentation by restriction from one of the members with a presentation.

## Points to watch

- `SheafOfModules.IsQuasicoherentOnSite` and `SheafOfModules.HasGlobalPresentation` are the library's own notions for the local condition of Tag 03DL(6) and its global presentation: quasi-coherence asks that every object have a covering on whose members the restriction has a global presentation.
- The equivalences use covering families indexed in the object universe `u`. The module docstring also lists an unprimed form of the quasi-coherent-restriction equivalence; only the primed one is in this file.
- No sheafification hypotheses appear: the proof of `overFunctor_preservesColimits` obtains sheafification for abelian groups at `max u v w t`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DN](https://stacks.math.columbia.edu/tag/03DN) | `isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation` | quasi_coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/Quasicoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_isQuasicoherentOnSite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
