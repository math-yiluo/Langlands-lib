# Laurent monomial modules for projective charts

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.LaurentCharts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `S ⊆ Fin (n + 1)` and `d : ℤ`, `laurentMonomials n d S` is the set of integer exponent vectors `e : Fin (n + 1) → ℤ` with `∑ i, e i = d` and `0 ≤ e i` for `i ∉ S`. `twistChart R n d S` is the `R`-submodule of `(Fin (n + 1) → ℤ) →₀ R` of families supported on those vectors, for a commutative ring `R`. Enlarging `S` enlarges the module (`twistChart_mono`), and `twistChart_iInf` identifies the meet of a family of charts with the submodule supported on the intersection of their monomial sets. For `0 < n`, `iInter_laurentMonomials_singleton` and `twistChart_iInf_singleton` show that the intersection of the charts `S = {i}` over all `i` is the chart `S = ∅`: given `i`, pick `j ≠ i`, and the chart `{j}` already forces `0 ≤ e i`.

For `S = ∅` all exponents are nonnegative, so `twistChart_eq_bot_of_neg` makes the module zero for `d < 0`. For `0 ≤ d`, `twistChartEmptyLinearEquiv` identifies it with `MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d.toNat` by reindexing its basis by natural exponent vectors (`laurentMonomialsEmptyEquiv`). The singleton intersection needs `0 < n`; the empty-chart formulas do not.

The module docstring also lists, among its main results, a formula for the chart of a union of sets `S`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/LaurentCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.mem_twistChart`, `Stacks.ProjectiveSpace.Cohomology.single_mem_twistChart`, `Stacks.ProjectiveSpace.Cohomology.twistChart_sup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
