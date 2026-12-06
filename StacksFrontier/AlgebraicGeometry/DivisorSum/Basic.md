# Powers of effective Cartier divisor ideals

Module `StacksFrontier.AlgebraicGeometry.DivisorSum.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data I defining an effective Cartier divisor on a scheme, `isEffectiveCartierDivisor_pow` proves that Iⁿ defines an effective Cartier divisor for every n ∈ ℕ. The case n = 0 is the unit ideal, defining the empty divisor. The inductive step uses `AlgebraicGeometry.isEffectiveCartierDivisor_mul`, from an imported file: a product of two such ideals is again one. The n-fold divisor sum is represented by a power of the defining ideal, not by Mathlib's `+` on ideal sheaf data, which is `⊔`.

The module docstring also announces the finite sums ∑ nᵢ Dᵢ and containments between summands and sums; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WT](https://stacks.math.columbia.edu/tag/01WT) | `AlgebraicGeometry.Scheme.IdealSheafData.instMul` | the sum of two effective Cartier divisors, as the product of their sheaves of ideals |
| [01WT](https://stacks.math.columbia.edu/tag/01WT) | `AlgebraicGeometry.Scheme.IdealSheafData.instPowNat` | the `n`-fold sum `nD` of the remark following the definition; the general sum `∑ nᵢ Dᵢ` is the `Finset` product of these |
| [01WT](https://stacks.math.columbia.edu/tag/01WT) | `AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul` | the defining ideal of the sum on an affine open is the product of the two defining ideals, so the construction computes what the definition says |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 III 7.1 | `AlgebraicGeometry.Scheme.IdealSheafData.instPowNat` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DivisorSum/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.IdealSheafData.ideal_finsetProd_eq_prod`, `AlgebraicGeometry.Scheme.IdealSheafData.mul_le_left`, `AlgebraicGeometry.Scheme.IdealSheafData.mul_le_right`, `AlgebraicGeometry.Scheme.IdealSheafData.pow_le_pow_right_of_le`, `Stacks.Divisors.exists_affineOpen_ideal_mul_eq_span`, `Stacks.Divisors.isEffectiveCartierDivisor_prod`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
