# Replacing terms above a degree by objects of dimension zero

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BoundedCohomologicalDimension.Resolution.ReplacementAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a bounded cohomological dimension function d on an abelian category. Given an integer m, `Stacks.BoundedCohomologicalDimension.exists_dZero_above` gives a quasi-isomorphism from a cochain complex K to a complex with d-value zero in every degree at least m and unchanged d-values in lower degrees. It applies an elementary replacement at each successive degree, using the identity step when that term already has d-value zero. Each degree and its adjacent differentials stabilize, so the frozen components define the new complex `AboveConstruction.Pcomplex` and comparison `AboveConstruction.gmap`. In any given degree a sufficiently late finite-stage comparison computes the cohomology map, hence the comparison is a quasi-isomorphism (`AboveConstruction.gmap_quasiIso`).

If K satisfies `TendsToNegInfty`, the chosen cutoff leaves only finite d-values below it. This gives `exists_finite_d_qis`, preserving the same tail condition. The file also defines `DegreewiseECData`, which records successive quasi-isomorphisms whose components eventually become isomorphisms in each degree, and whose terms eventually have d-value zero in each degree; `ECData_prepend` prepends a quasi-isomorphism to such data. The separate descent step `XiDescent.stepC`, with quasi-isomorphism `XiDescent.stepF` (`stepF_qis`), chooses the least degree attaining the greatest positive-term contribution n+d(Kⁿ) in a complex that is `Reduced` (finite d-values, the growth condition, positive d-values bounded above), replaces that term, and keeps the complex reduced (`XiDescent.step_reduced`). Iteration of that descent to achieve d-value zero in every degree is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/ReplacementAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
