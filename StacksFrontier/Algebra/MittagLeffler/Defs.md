# Mittag-Leffler modules and systems

Module `StacksFrontier.Algebra.MittagLeffler.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring `R : Type u`, not necessarily commutative, and a diagram `F : J ⥤ ModuleCat.{v} R` over any category `J`, `CategoryTheory.Functor.IsMittagLefflerSystem F` holds when every `F.obj j` is finitely presented and, for every `N : ModuleCat.{v} R`, the inverse system `F.op ⋙ yoneda.obj N` of the sets `Hom_R(F.obj j, N)`, with precomposition as transition maps, satisfies Mathlib's `Functor.IsMittagLeffler`. The test modules lie in the universe of the members, and `J` need not be filtered.

Over a commutative ring `R`, for linear maps `f : P → M` and `g : P → Q` with common source, `Dominates f g` (`g` dominates `f`) means `Ker(f ⊗ id_N) ⊆ Ker(g ⊗ id_N)` for every `R`-module `N` in a universe given as an explicit parameter; `DominateEachOther f g` is domination both ways. The module predicate `IsMittagLeffler R M` asks that every map `f` from a finitely presented `P` to `M` have a map `g : P → Q`, `Q` finitely presented, with `DominateEachOther f g`; the universes of `P`, `Q` and `N` are independent parameters. `isMittagLeffler_def_iff` restates it with equality of the two kernels. `Module.IsMittagLefflerKerEq R M` is the same condition with `P`, `Q` and `N` all in the universe of `M`, written with the kernels of `f.rTensor N` and `g.rTensor N`.

`Module.mittagLeffler_of_linearEquiv`: given `e : M ≃ₗ[R] N`, `Module.IsMittagLefflerKerEq R N` implies `Module.IsMittagLefflerKerEq R M`, since a witness for `e ∘ f` serves for `f`, `e.rTensor T` being an equivalence. `LinearMap.exists_comp_eq_of_ker_le`: a linear map whose kernel contains the kernel of a surjection `π` factors through `π`.

The module property `IsMittagLeffler` is distinct from Mathlib's `CategoryTheory.Functor.IsMittagLeffler`, the condition on an inverse system used in `IsMittagLefflerSystem`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059A](https://stacks.math.columbia.edu/tag/059A) | `IsMittagLefflerSystem` |  |
| [059F](https://stacks.math.columbia.edu/tag/059F) | `IsMittagLeffler` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
