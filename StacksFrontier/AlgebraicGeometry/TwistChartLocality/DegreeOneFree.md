# A basis for the twist on a degree-one standard chart

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.DegreeOneFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be graded by 𝒜 : ℕ → Submodule R A and f ∈ 𝒜 1. `twistDegreeZeroBasis` is a one-element basis, over the degree-zero localization A₍f₎, of the degree-zero localization `GradedModuleDegreeZeroLocalization 𝒜 (twistGrading 𝒜 t) f` of the t-th twist, for every t ∈ ℤ; its vector is the generator `twistGen` (`twistDegreeZeroBasis_apply`). The generator is fᵗ written as the fraction f^a / f^b with a = `numExp t`, b = `denExp t` and a − b = t (`numExp_eq`), so negative t is allowed; the numerator has the right degree because f has degree one (`pow_numExp_mem_twistGrading`).

The basis is built first in the base-change model `twistAway 𝒜 f 1 t` inside A[1/f] (`twistAwayBasis`, with vector the unit fᵗ by `twistAwayBasis_apply`): fᵗ spans that module (`span_range_const_eq_twistAway`) and is linearly independent (`linearIndependent_const_awayUnit_zpow`), both from imported results. It is then transported along `twistAwayEquiv`, which carries `twistGen` to fᵗ (`twistAwayEquiv_twistGen`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/DegreeOneFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistChartDegreeOne.free_twistDegreeZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
