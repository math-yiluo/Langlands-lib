# Local freeness from flatness over the base and on the fibre

Module `StacksFrontier.AlgebraicGeometry.FiberRank.FlatFibreFiniteFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S be a morphism of finite presentation, F a finitely presented module on X and x a point of X. Assume that F is flat over S at x, and that the pullback of F to the fibre of f through x has flat stalk at `f.asFiber x` over the local ring of the fibre. Then `exists_iso_free_over_of_flat_over_at_of_flat_fiber_stalk` gives an open neighbourhood U of x and n with F restricted to U isomorphic to the free module on `ULift (Fin n)`.

The proof applies the imported fibrewise flatness criterion to the pair 𝟙 X, f:

- `isFlatOverAt_id_iff`: on a ringed space, flatness of a module over the identity morphism at a point is flatness of its stalk over the local ring there.
- `isIso_fiberHom_id`: the morphism comparing the fibre of 𝟙 X ≫ f with the fibre of f is an isomorphism, being a base change of 𝟙 X.
- `flat_stalk_of_isFlatOverAt_of_flat_fiber_stalk`: for f locally of finite presentation and a nonzero stalk, the two hypotheses give flatness of the stalk of F at x over the local ring of X.

A zero stalk is free of rank zero; a nonzero stalk is finite and flat over a local ring, hence free. A finite basis of the stalk then spreads to a trivialization near x by finite presentation, through the imported `Stacks.SheafOfModules.exists_iso_free_over_of_stalk_iso_free`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080Q](https://stacks.math.columbia.edu/tag/080Q) | `exists_iso_free_over_of_flat_over_at_of_flat_fiber_stalk` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiberRank/FlatFibreFiniteFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
