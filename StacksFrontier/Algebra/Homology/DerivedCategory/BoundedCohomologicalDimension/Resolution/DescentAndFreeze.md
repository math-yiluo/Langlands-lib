# A quasi-isomorphic complex with termwise dimension bound zero

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BoundedCohomologicalDimension.Resolution.DescentAndFreeze`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category with `BoundedCohomologicalDimension d`, the theorem `Stacks.BoundedCohomologicalDimension.exists_dZero_qis` gives a quasi-isomorphism K ⟶ L such that d(Lⁿ)=0 for every n. It assumes that sufficiently far to the left d(Kⁿ) is finite and n+d(Kⁿ) tends to −∞ (`TendsToNegInfty`). It does not assume finite d-values in every degree: a preliminary quasi-isomorphism gives that property while preserving the growth condition, and the case of finite values is `exists_dZero_qis_of_finite`.

## Proof

With all values finite, first replace above degree zero to make that part have d-value zero. The remaining iterative replacement (the descent sequence `XiDescent.seqC`) acts on the least degree attaining the largest contribution n+d(Kⁿ) among terms with positive d-value. One step cannot increase that maximum (`XiDescent.step_xi_le`); while it stays fixed, the least attaining degree moves right (`step_min_increase`) within a finite interval. Therefore every fixed contribution level is eventually passed (`xi_eventually_below`). The construction `exists_DegreewiseECData` obtains a sequence of quasi-isomorphisms (`DegreewiseECData`) whose transitions in any fixed degree eventually become isomorphisms and whose terms in that degree eventually have d-value zero.

`DegreewiseECData_qis` builds the resulting complex `DiagFreeze.Pcomplex` from a sufficiently late term in each degree, transporting differentials via the later transition isomorphisms. A stage late enough in three consecutive degrees verifies the differential-square condition and computes the homology in the middle. The comparison from K is thus a quasi-isomorphism (`DiagFreeze.gmap_quasiIso`), without assuming existence of a categorical colimit. The theorem `main_theorem_07k6` is the tagged alias of the final result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07K6](https://stacks.math.columbia.edu/tag/07K6) | `(declaration not identified)` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/DescentAndFreeze.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
