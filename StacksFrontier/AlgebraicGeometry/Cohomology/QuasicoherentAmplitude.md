# Upper cohomological amplitude from vanishing on quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.Cohomology.QuasicoherentAmplitude`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme and `F : X.Modules ⥤ B` an additive functor to an abelian category `B` with a derived category, countable products and exact countable products, and let `F` preserve countable products. Let `RF : DerivedCategory X.Modules ⥤ DerivedCategory B` be a total right derived functor of `F` with unit `alpha`, the derived category of `X.Modules` being the locally small model `Scheme.Modules.hasDerivedCategory`. Assume that `(F.rightDerivedPlus p).obj M` is zero in all integer degrees `p ≥ N` for every quasi-coherent module `M`, where `N : ℕ`. Then `isLE_obj_of_isZero` proves that if `E` has quasi-coherent cohomology sheaves and is `≤ b`, then `RF(E)` is `≤ b + N - 1`. This is the upper-bound assertion of Tag 08D4 part (3).

For an object bounded on both sides, the bound follows by induction on the length of the range, splitting off the top degree with the truncation triangle `τ_{≤ b-1}E ⟶ E ⟶ τ_{≥ b}E` down to an object with only one nonzero cohomology sheaf, where the hypothesis is exactly the required estimate after shifting. An object bounded only above is the derived limit of its truncations `τ_{≥ -n}E` (Tag 08D3, `exists_isDerivedLimit_truncGETower_of_isQuasicoherent`), and `RF` carries this derived limit to a derived limit (Tag 08U1, `isDerivedLimit_map_rightDerivedFunctor`). Exactness of countable products then gives a bound with one degree of slack. A final truncation triangle isolates the top cohomology sheaf and removes that degree, yielding the stated bound.

The module docstring also announces the lower bound of part (3) and the homology isomorphisms of parts (1) and (2); none of them is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D4](https://stacks.math.columbia.edu/tag/08D4) | `isLE_obj_of_isZero` | part (3), upper bound |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/QuasicoherentAmplitude.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 14 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.QuasicoherentAmplitude.isGE_obj`, `Stacks.QuasicoherentAmplitude.isGE_of_computing_kInjectives`, `Stacks.QuasicoherentAmplitude.isIso_homology_map_truncGE_of_isZero`, `Stacks.QuasicoherentAmplitude.isIso_homology_map_truncLE`, `Stacks.QuasicoherentAmplitude.kInjectiveComputationIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
