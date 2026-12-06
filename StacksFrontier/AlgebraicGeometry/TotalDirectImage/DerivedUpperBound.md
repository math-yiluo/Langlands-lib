# An upper bound for unbounded derived functors from a sheaf bound

Module `StacksFrontier.AlgebraicGeometry.TotalDirectImage.DerivedUpperBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isLE_rightDerivedFunctor_obj_addCommGrpCat`: let X be a scheme, let F send 𝒪_X-modules to abelian groups, be additive and preserve countable products, and let (RF, α) be a total right derived functor of F on the unbounded derived category D(𝒪_X), taken in the standard model `HasDerivedCategory.standard`. If RᵖF vanishes on quasi-coherent modules for every p ≥ N, then RF sends an object with quasi-coherent cohomology concentrated in degrees ≤ b to one concentrated in degrees ≤ b + N − 1.

The general steps hold for abelian categories A, B:

- `Stacks.SmallDerivedCategory.isLE_obj_singleFunctor_obj_of_isZero_rightDerivedPlus`: if A has enough injectives, every complex maps quasi-isomorphically to a K-injective one, R is a total right derived functor of an additive F and RᵖF(M) = 0 for p ≥ N, then R of M placed in degree n lies in degrees ≤ n + N − 1.
- `Stacks.SmallDerivedCategory.isLE_obj_of_isGE`: if a triangulated R commuting with shifts sends each object of a class P (closed under isomorphisms, containing zero) placed in degree n into degrees ≤ n + d, it sends every object in degrees [a, b] with cohomology in P into degrees ≤ b + d; `isLE_obj_of_isGE_of_isLE_single` is the case a = b.
- `DerivedCategory.prop_homologyFunctor_truncLE_obj` and `DerivedCategory.prop_homologyFunctor_truncGE_obj`: the truncations of E keep the property that all cohomology objects lie in P.
- `isQuasicoherentModules` is quasi-coherence as a property of objects of `X.Modules`, closed under isomorphisms and containing zero (`isQuasicoherent_zero`).

The bounded case is an induction on the length of the range of degrees, splitting off the top cohomology object with the canonical truncation triangle. In the main proof, an object K in degrees ≤ c with quasi-coherent cohomology is the derived limit of its truncations τ_{≥ −n}K, by a result of another file; RF carries this derived limit to a derived limit because F preserves countable products, and the derived limit costs one degree, so RF(K) lies in degrees ≤ c + N. Applying this to τ_{≤ b−1}E and the single-degree bound to τ_{≥ b}E in the truncation triangle at b gives b + N − 1.

The module docstring also announces part (2) of Tag 08D4, on the map induced in cohomology by a truncation; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D4](https://stacks.math.columbia.edu/tag/08D4) | `isLE_rightDerivedFunctor_obj_addCommGrpCat` | part (3), upper bound |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TotalDirectImage/DerivedUpperBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_addCommGrpCat`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
