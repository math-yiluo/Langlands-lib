# Flat Mittag-Leffler modules and smallest submodules carrying a tensor

Module `StacksFrontier.Algebra.MittagLeffler.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `M` a flat `R`-module. Say a submodule `N` of an `R`-module `F` carries `x ∈ F ⊗[R] M` when `x` lies in the image of `N ⊗[R] M → F ⊗[R] M`. The file proves Tag 0AS6: if `M` is moreover Mittag-Leffler, the submodules carrying `x` have a least element, which is finitely generated; and Tag 059S: a flat `M` is Mittag-Leffler if and only if such least elements exist for all finite free `F`. Being Mittag-Leffler is written out as condition (1) of Tag 059E: every `f : P → M` from a finitely presented `P` has `g : P → Q`, `Q` finitely presented, with `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for all `N`.

## Main results

Both take `R : Type u` with `Small.{v} R` (automatic when `R : Type v`) and a flat `M : Type v`, with all test modules in `Type v`.

- `Submodule.exists_fg_isLeast_mem_range_rTensor_subtype_of_mittagLeffler` (also `Stacks.MittagLeffler.SmallestSubmodule.solution`): if `M` satisfies the condition, then for every `F : Type v` and `x : F ⊗[R] M` there is a finitely generated `F'` that is `IsLeast` in the set of `N` with `x ∈ LinearMap.range (N.subtype.rTensor M)`.
- `Module.mittagLeffler_iff_exists_isLeast_mem_range_rTensor_subtype` (also `Stacks.MittagLeffler.FlatCharacterization.solution`): the condition holds if and only if for every finite free `F : Type v` (`Module.Free` and `Module.Finite`) and every `x` such a least submodule exists.

## Proof

For Tag 0AS6, Tag 059M turns the condition into injectivity of the comparison map `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)`; applied to the quotients `F/N i` and combined with flatness, it shows that the infimum of any family of submodules carrying `x` carries `x`. The least one is finitely generated because a finitely generated submodule of it already carries `x`.

The converse of Tag 059S does not follow the source, which uses Lazard's theorem (Tag 058G) and Remark 059G. It reduces by Tag 05CP to a map `f : F → M` from a finite free `F` with basis `b`, takes the least carrier of `∑ i, b i ⊗ f (b i)`, and pairs a finite generating family of it against `F` through the dual basis to obtain a witness `g` into `Fin k → Shrink.{v} R`, a copy of `R^k` in `Type v`.

## Watch for

- Carrying is membership in the range of `N.subtype.rTensor M`, and "smallest" is `IsLeast`.
- Flatness is assumed in both statements; the comments give counterexamples without it.
- The characterization of Tag 059S asserts no finite generation of the least submodule.

## References

Tags 0AS6 and 059S; the comments also cite Tags 059M, 05CP, 058G, 059G and 059E, among others.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AS6](https://stacks.math.columbia.edu/tag/0AS6) | `Submodule.exists_fg_isLeast_mem_range_rTensor_subtype_of_mittagLeffler` | Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M and 05CQ; `x ∈ N ⊗_R M` is membership in the range of `N.subtype.rTensor M`, and `smallest` is `IsLeast`. Test data in the universe of `M` and `F`, whence `Small.{v} R`. See the module docstring. |
| [059S](https://stacks.math.columbia.edu/tag/059S) | `Module.mittagLeffler_iff_exists_isLeast_mem_range_rTensor_subtype` | Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M and 0AS6; `finite free` is `Module.Free` and `Module.Finite`, `x ∈ F' ⊗_R M` is membership in the range of `F'.subtype.rTensor M`, and `smallest` is `IsLeast`. Test data in the universe of `M`, whence `Small.{v} R`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
