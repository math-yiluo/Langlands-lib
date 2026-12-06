# Quasi-coherence on a site with the bottom topology

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasicoherentChaoticSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site, with `X.J = ⊥` so only the maximal sieves cover, and let `F` be a sheaf of modules in the ring section universe. For an arrow `f : U ⟶ V`, `Stacks.SheafOfModules.canonicalMap` is the map from `𝒪(U) ⊗_{𝒪(V)} F(V)` to `F(U)` adjoint to the semilinear restriction. The theorem `isQuasicoherent_iff_canonicalMap_isIso` says that `F.IsQuasicoherentOnSite` holds exactly when this map is invertible for every arrow.

A covering family in the bottom topology contains a split epimorphism because the identity belongs to the sieve it generates (`splitArrow_of_bot_cover`). Therefore quasi-coherence gives, for each object `V`, a split epimorphism `W ⟶ V` such that the restriction of `F` to the slice over `W` has a global presentation (`splitPresentation_of_isQuasicoherent`). Composed with the section `V ⟶ W`, an arrow `U ⟶ V` becomes an arrow of that slice with the same base-change map. On the bottom site, evaluation preserves colimits, so the base-change isomorphism for the unit sheaf extends to coproducts of units and then to cokernels.

Conversely, work on the slice at each `V`, which has terminal object `Over.mk (𝟙 V)` and bottom topology by `botTopologyOver`. Present the module of sections at the terminal object by free modules on its sections and on the kernel of the resulting surjection. This gives a diagram of coproducts of unit sheaves; its cokernel agrees with the given sheaf on every object by the assumed base-change isomorphisms. The identity cover of each object then witnesses quasi-coherence. The auxiliary lemma `botWEqualsLocallyBijective` identifies the maps of abelian-group presheaves inverted by sheafification with locally bijective maps in any section universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GZN](https://stacks.math.columbia.edu/tag/0GZN) | `isQuasicoherent_iff_canonicalMap_isIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasicoherentChaoticSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
