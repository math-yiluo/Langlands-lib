# Detecting injectivity at associated points

Module `StacksFrontier.AlgebraicGeometry.AssociatedPointsMono.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme a map between quasi-coherent modules is a monomorphism if it is injective on the stalks at all associated points of its source (`mono_of_stalk_injective_on_associatedPoints`, [Stacks Project, Tag 0AVL](https://stacks.math.columbia.edu/tag/0AVL)). A point is associated to the source when the maximal ideal of its local ring is an associated prime of the source stalk.

On an affine open `U`, a nonzero kernel of the map on sections would contain an element `k` whose annihilator is a prime `p` of `Γ(X, U)`, since that ring is Noetherian; `primeIdealOf_isoSpec_inv` gives the point `y ∈ U` with prime `p`. By `colon_germ_eq`, the annihilator of the germ of `k` at `y` is the maximal ideal of `𝒪_{X,y}`; its proof uses `exists_smul_eq_zero_of_germ_eq_zero` (a germ vanishes only if a function not vanishing at `y` kills the section) and that `𝒪_{X,y}` is the localization at `p`. So `y` is associated and the germ of `k` is nonzero but maps to zero, a contradiction; this is `injective_app_of_isAffineOpen`. Injectivity on every stalk follows by shrinking to affine neighbourhoods (`injective_stalkFunctor_map`), then on sections over every open, and `mono_of_app_injective` concludes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AVL](https://stacks.math.columbia.edu/tag/0AVL) | `mono_of_stalk_injective_on_associatedPoints` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AssociatedPointsMono/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
