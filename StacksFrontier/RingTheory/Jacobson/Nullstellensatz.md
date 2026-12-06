# A field finitely generated over a subring

Module `StacksFrontier.RingTheory.Jacobson.Nullstellensatz`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a field K is of finite type as an algebra over a commutative ring R, `Algebra.IsAlgebraic.of_finiteType` proves algebraicity over R. For an injective structure map it passes to the fraction field and uses the finite-type field extension criterion there. In the noninjective case a nonzero element of the kernel supplies a constant polynomial relation.

`IsIntegral.of_smul_isLocalization` says that integrality of mx over R, for m in the inverted submonoid and compatible scalar actions, implies integrality of x over the localization: m becomes a unit. When `R → K` is injective, `exists_isField_localizationAway_and_finite_of_finiteType` finds an `r ∈ R` such that `R[1/r]` is a field and K is finite over it in a compatible scalar tower. Clear denominators in integral relations for finitely many algebra generators, then invert the common multiplier. The extension becomes integral and of finite type, hence finite, and integrality of K over the localized subring forces that subring to be a field.

The module docstrings of the file also announce the cardinality variants (non-bijective polynomial expressions of an operator, Jacobson rings of small rank, base changes along large fields); none of them is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00FY](https://stacks.math.columbia.edu/tag/00FY) | `exists_isField_localizationAway_and_finite_of_finiteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Jacobson/Nullstellensatz.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 4 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
