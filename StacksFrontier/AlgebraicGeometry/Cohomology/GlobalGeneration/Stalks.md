# Generation by global sections, tested on stalks

Module `StacksFrontier.AlgebraicGeometry.Cohomology.GlobalGeneration.Stalks`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O_X` be a sheaf of rings on a topological space `X` and `F` a sheaf of `O_X`-modules. A family `s : I → F.sections` of global sections determines a morphism `⨁_{i ∈ I} O_X ⟶ F` from the free sheaf (`F.freeHomEquiv.symm s`). The file shows that this morphism is an epimorphism exactly when, at every point `x`, the germs of the `s i` span the stalk `F_x` over `O_{X,x}`.

## Main definitions and results

- `generates_iff_stalkwise_generates`: `Epi (F.freeHomEquiv.symm s)` holds iff for every `x : X` the germs of the `s i` at `x` span `F_x`.
- `epi_iff_stalk_surjective`: a morphism of sheaves of `O_X`-modules is an epimorphism iff it is surjective on every stalk.
- `freeStalkCoproductIso`, `freeStalkLinearEquiv`: the stalk at `x` of the free sheaf on `I` is the coproduct of `I` copies of the stalk of `O_X`, hence `I →₀ O_{X,x}`; `stalkUnitLinearEquiv` identifies the stalk of `O_X` as a module over itself.
- `freeHom_stalk_range`, `freeHom_stalk_surjective_iff_span`: the image of the stalk map of the morphism from the free sheaf is the span of the germs of the `s i`.
- `exists_stalkBasis_of_isIso_freeHom`: if the morphism from the free sheaf is an isomorphism, then at every point the germs of the `s i` form an `O_{X,x}`-basis of `F_x`, and the basis is given explicitly by those germs.

## Proof

The stalk functor preserves colimits, so it turns the coproduct presentation of the free sheaf into a direct sum, with the basis vector at `i` going to the germ of `s i`. Epimorphisms are detected on stalks because a section of a sheaf is determined by its germs.

## Watch for

Everything is in one universe `u`: the space, the rings and the index type `I`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01AN](https://stacks.math.columbia.edu/tag/01AN) | `generates_iff_stalkwise_generates` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/GlobalGeneration/Stalks.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
