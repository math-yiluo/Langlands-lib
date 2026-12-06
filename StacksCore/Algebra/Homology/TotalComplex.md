# The total complex of a double complex

Module `StacksCore.Algebra.Homology.TotalComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K` be a bicomplex in a preadditive category with a total complex shape, and let `π(p,q)` denote total degree. If the category has finite coproducts and each fiber of `π` has only finitely many nonzero terms of `K`, `HomologicalComplex₂.hasTotal_of_finite` supplies `K.HasTotal` in the target shape. The proof uses the finite-support coproduct criterion for graded objects.

For a ℤ-indexed cochain bicomplex with an existing total complex, `HomologicalComplex₂.ιTotal_d_up_ℤ` computes the differential from degree `p+q` to `p+q+1` on the `(p,q)`-summand. Its two components are the first differential and the second differential multiplied by `(-1)^p`, composed with their target inclusions. The proof expands the total differential into its two summands and evaluates the shape signs.

With a decidable target index equality and totals for both bicomplexes, `HomologicalComplex₂.total.stacks_map_zero` sends the zero morphism to zero, by extensionality on the total complex. The file does not prove general additivity of the totalization functor.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `hasTotal_of_finite` | existence: finite coproducts, finitely many nonzero `A^{p, n - p}` for each `n` |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `ιTotal_d_up_ℤ` | the tag's formula `d₁ + (-1)^p d₂` on each summand, for `ℤ`-cochain complexes |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `HomologicalComplex₂.total` | for any shapes with a `TotalComplexShape`, over any preadditive category |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `HomologicalComplex₂.HasTotal` | the tag's "if it exists": each `⨁_{π (p, q) = n} A^{p, q}` exists |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `HomologicalComplex₂.total_d` | the differential is `D₁ + D₂` |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `HomologicalComplex₂.d₁_eq` | `D₁` acts on the summand `A^{p, q}` by `ε₁ • d₁^{p, q}` |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `HomologicalComplex₂.d₂_eq` | `D₂` acts on the summand `A^{p, q}` by `ε₂ • d₂^{p, q}` |
| [012Z](https://stacks.math.columbia.edu/tag/012Z) | `HomologicalComplex₂.totalFunctor` | `Tot` as a functor |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 Vbis 2.3.2 | `ιTotal_d_up_ℤ` | differential formula |
| SGA | 4 XVII 1.1.4 | `ιTotal_d_up_ℤ` | double complex, ⊕ case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Algebra/Homology/TotalComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `HomologicalComplex₂.instAdditiveHomologicalComplexTotalFunctor_stacksCore`, `HomologicalComplex₂.total.map_add`, `HomologicalComplex₂.total.map_neg`, `HomologicalComplex₂.total.map_sub`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `HomologicalComplex₂.total.map_zero` is `HomologicalComplex₂.total.stacks_map_zero` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
