# Cohomology along an affine morphism

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S` and a quasi-coherent module `F` on `X`, `cohomologyIsoPushforward` compares `H^n(X, F)` with `H^n(S, f_* F)` for every natural degree `n`. It is an isomorphism of modules over Γ(S, ⊤), with the scalars on the first side restricted along `f.appTop`. This is [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W).

Restriction of scalars is exact, so `restrictScalarsRightDerivedIso` computes the left side as the derived functor of the composite of pushforward and global sections on `S`. The collapse below reduces that derived functor to the cohomology of `f_* F`: quasi-coherent modules are acyclic for affine pushforward (`rightAcyclic_pushforward_of_isAffineHom`, [Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)), and the direct image of an injective module is acyclic for global sections, along any morphism (`rightAcyclic_moduleGlobalSections_pushforward_obj`, [Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)). The argument does not require pushforward to preserve injectivity.

The general collapse identifies R^n(G ∘ F)(X) with R^n G (F X), that is `((F ⋙ G).rightDerived n).obj X ≅ (G.rightDerived n).obj (F.obj X)`, at an `F`-acyclic object `X` when `F` sends injectives to `G`-acyclic objects. It is `rightDerivedPlusCollapseIso` in integer degrees and `rightDerivedCollapseIso` in natural degrees, and rests on `rightDerivedFunctorPlusObjSingleIso`: the right derived functor of `F` takes `X[0]` to `F(X)[0]` when `X` is `F`-acyclic.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [089W](https://stacks.math.columbia.edu/tag/089W) | `cohomologyIsoPushforward` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyComparison/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
