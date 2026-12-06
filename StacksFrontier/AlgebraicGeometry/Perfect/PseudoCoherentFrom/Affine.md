# Pseudo-coherence and associated sheaves on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentFrom.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and `M` a cochain complex of `A`-modules; applying the associated-sheaf functor `~` (`tilde.functor`) degreewise gives a complex of `𝒪`-modules on `Spec A`. The main results, in the namespace `AlgebraicGeometry.RingedSpace`, are Stacks Tag 08E7:

- `isPseudoCoherentFrom_tilde_iff`: the complex of sheaves is `m`-pseudo-coherent (Stacks Tag 08CB, `IsPseudoCoherentFrom`) exactly when `M` is `m`-pseudo-coherent as a complex of modules (Stacks Tag 064Q, `StacksDraft.PseudoCoherence.IsPseudoCoherentFrom`);
- `isPseudoCoherent_tilde_iff`: the same for pseudo-coherence.

On the module side an `m`-pseudo-coherent approximation is a bounded complex of finite free modules with a map inducing isomorphisms on cohomology above `m` and a surjection in degree `m`.

`isStrictlyPerfect_tilde_of_isBoundedFiniteFree` shows that such a bounded finite free complex sheafifies to a strictly perfect complex (each term by `isDirectSummandOfFiniteFree_tilde_of_finite_free`). Since `~` is exact, `mapDerivedCategoryHom`, `isIso_homologyMap_mapDerivedCategoryHom` and `epi_homologyMap_mapDerivedCategoryHom` carry the cohomology conditions of the approximation to the sheaf side, and `isPseudoCoherentFrom_tilde_of_module` gives the easy direction with the one-member cover of `Spec A`. The instances `tilde_functor_additive`, `tilde_functor_preservesZeroMorphisms`, `tilde_functor_preservesFiniteLimits` and `tilde_functor_isLeftAdjoint` register the exactness of `~` at the spelling used here.

For the converse, `exists_isZero_homology_of_isPseudoCoherentFrom` shows that on a quasi-compact ringed space the cohomology of an `m`-pseudo-coherent object vanishes in all large degrees: each local strictly perfect approximation is bounded, finitely many of their opens cover, and `isZero_of_restrictModules` makes a module zero when its restrictions to a covering vanish. Since `~` is fully faithful, the cohomology of `M` vanishes in the same degrees. A private lemma then argues by induction on the length of the window of possibly nonzero cohomology above `m`: the top cohomology sheaf is of finite type (Stacks Tag 08DN), so the top cohomology module is finite and has a finite free approximation; its cone has a shorter window and is still `m`-pseudo-coherent on the sheaf side (Stacks Tag 08CD), and the distinguished triangle recovers `m`-pseudo-coherence of `M`.

For `isPseudoCoherent_tilde_iff`, both sides are equivalent to `m`-pseudo-coherence for every `m`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08E7](https://stacks.math.columbia.edu/tag/08E7) | `isPseudoCoherentFrom_tilde_iff` | m-pseudo-coherent |
| [08E7](https://stacks.math.columbia.edu/tag/08E7) | `isPseudoCoherent_tilde_iff` | pseudo-coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentFrom/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
