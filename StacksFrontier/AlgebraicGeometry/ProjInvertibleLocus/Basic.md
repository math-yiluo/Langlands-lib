# The open of invertibility for divisible twists on Proj

Module `StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded commutative ring `S = ⨁ₙ 𝒮 n` indexed by `ℕ`, `twistMultiplicationMap 𝒮 a b` is the map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` on `Proj 𝒮`, for integers `a`, `b`: the associated-sheaf tensor map followed by the sheaf map induced by multiplication `S(a) ⊗ S(b) → S(a + b)`, which preserves degrees (`twistMultiplication_preserves_grading`).

For `d : ℕ`, `IsGoodOpen 𝒮 d U` says that on the open `U` the pullbacks of all `𝒪(dn)` are invertible and the restrictions of the multiplication maps `𝒪(dn) ⊗ 𝒪(dm) ⟶ 𝒪(dn + dm)` are isomorphisms. `whereInvertible 𝒮 d` is the supremum of the good opens, and `le_whereInvertible_of_isGoodOpen` says a good open lies in it. `iSup_basicOpen_mul_eq_ratioLocus` identifies the union of the `D₊(pq)`, `p` of degree `e + d` and `q` of degree `e`, with `ProjShared.ratioLocus 𝒮 d` (by `rfl`).

For such `p` and `q`, `isInvertible_pullback_twistingSheaf_basicOpen_mul` proves that every `𝒪(dn)` becomes invertible on `D₊(pq)`, being isomorphic to the unit there through `(p/q)^n`. If the multiplication maps are isomorphisms over `D₊(pq)`, `isGoodOpen_basicOpen_mul_of_isIso_mul` concludes that `D₊(pq)` is good, and `ratioLocus_le_whereInvertible_of_isIso_mul` gives `ratioLocus 𝒮 d ≤ whereInvertible 𝒮 d`. Both keep the multiplication hypothesis, and the reverse inclusion is not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MO](https://stacks.math.columbia.edu/tag/01MO) | `twistMultiplicationMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjInvertibleLocus.instVAddNatInt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
