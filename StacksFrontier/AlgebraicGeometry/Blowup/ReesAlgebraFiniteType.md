# Degree-zero generators for the Rees module

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebraFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf I and a sheaf F of modules, `reesSectionZero` regards a section of F as a section of degree zero of the graded module `⨁ₙ ℐⁿF` (`reesGradedModule I F`) over the Rees algebra `⨁ₙ ℐⁿ`. Its underlying section is unchanged. The homogeneous action in fixed total degree is multiplication by the section of the structure sheaf represented by the homogeneous Rees coefficient (`val_smulSection_reesGradedModule`).

The sieve `reesSpanSieve` consists of the opens on which a restricted section lies in the span of products; it is covering for a homogeneous section (`reesSpanSieve_mem`). Expanding those products proves `exists_sum_smulSection_reesGradedModule`: locally, every homogeneous section is a finite sum of products of Rees coefficients with degree-zero sections. A family generating F over an open generates the degree-zero piece there (`generatesDegreeZeroPiece_reesGradedModule`); together with the local sums it generates the whole graded module there, with all generators in degree zero (`generates_reesGradedModule`), and `isFiniteType_reesGradedModule` gives finite type when the underlying presheaf of modules of F has finite type.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
