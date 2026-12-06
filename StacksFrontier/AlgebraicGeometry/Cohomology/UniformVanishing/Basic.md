# Affine covering numbers and uniform cohomology vanishing

Module `StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact open `W` in a scheme `X`, suppose any two affine opens contained in `W` have affine intersection. Then `isZero_cohomology_of_affineCoverNum_le_of_isCompact` shows that `Hgroup X.ringCatSheaf W p F` is zero for quasi-coherent `F` and every degree `p` at least `X.affineCoverNum W`, the minimal number of affine opens needed to cover `W`. The proof takes a minimal finite affine cover, whose nonempty finite intersections are affine by `isAffineOpen_finsetInf`, and runs a Mayer–Vietoris induction for the Ext-theoretic cohomology of the underlying abelian sheaf, moved back to `Hgroup` in positive degrees by `hgroupIsoSheafCohomology`. In degree `0` the open is empty, and `isZero_Hgroup_bot` gives zero cohomology over the empty open in all degrees. `isZero_cohomology_of_affineCoverNum_le` is the case of the whole of a quasi-compact scheme with affine diagonal (Tag 01XI). `isAffineOpen_inf_of_le` shows that inside an open `W` with affine diagonal the intersection of two affine opens is affine.

For a finite family of opens `U : Fin n → X.Opens`, `Scheme.coverDegreeBound` is the maximum, over nonempty index sets `I`, of `|I| + t(⋂_{i ∈ I} U i) - 1`, with `t` the affine covering number. `Scheme.le_coverDegreeBound` verifies the defining bound for each such `I`. These give the numerical threshold of Tag 071L; they do not themselves prove vanishing at that threshold. The module docstring also announces the vanishing theorems of Tag 071L, one of them with the covering hypothesis in the form of the source; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XI](https://stacks.math.columbia.edu/tag/01XI) | `isZero_cohomology_of_affineCoverNum_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isZero_cohomology_of_coverDegreeBound_le`, `AlgebraicGeometry.isZero_cohomology_of_coverDegreeBound_le_of_isSeparated`, `AlgebraicGeometry.isZero_cohomology_of_cover_bound`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
