# Polynomial coordinates on a standard projective chart

Module `StacksFrontier.RingTheory.GradedAlgebra.SymmetricAway.DegreeOneChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and give the polynomial algebra `A = R[Xⱼ : j ∈ σ]` its total-degree grading `homogeneousSubmodule σ R`. All names below are in the namespace `Stacks.SymmetricAway`. `chartRing R i` is the degree-zero localization `A₍Xᵢ₎` for `i ∈ σ`, and `mkChart` forms `p / Xᵢ ^ n` for `p` homogeneous of degree `n`. `chartAlgEquiv` identifies the polynomial algebra in variables indexed by `j ≠ i` with this chart ring via `toChart`, sending the `j`-th variable to `Xⱼ / Xᵢ`.

`dehomogenize` sets `Xᵢ = 1`, and `chartSpecialize` extends it to the chart because `Xᵢ` maps to a unit. `toChartFull_eq_mkChart` evaluates a homogeneous polynomial at the ratios `Xⱼ / Xᵢ`, including `Xᵢ / Xᵢ = 1`, to give its corresponding fraction. Thus every fraction of equal numerator and denominator degrees is in the image of `toChart`; specialization followed by evaluation on generators gives the inverse identity on the polynomial algebra. `freeChartRing` transfers freeness over `R`. `gradeZeroRingEquiv` identifies `A₀` with `R`, and `flatChartRing` uses this equivalence and `flat_of_baseRingEquiv` to prove flatness over `A₀`. `adjoin_range_X_gradeZero` shows by polynomial induction that the variables generate `A` over `A₀`; the index type need not be finite. The file cites Stacks [01MB](https://stacks.math.columbia.edu/tag/01MB) and [02TX](https://stacks.math.columbia.edu/tag/02TX).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GradedAlgebra/SymmetricAway/DegreeOneChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
