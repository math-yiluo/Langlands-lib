# Shifts of products of graded character duals

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DualShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring and jᵢ, j′ᵢ ∈ ℤ for an index type with decidable equality in the universe of the base ring. If j′ᵢ = jᵢ + e for every i, `DifferentialGraded.LeftModule.dualDirectSumShiftsIso` gives (⨁ᵢ A[j′ᵢ])^∨ ≅ ((⨁ᵢ A[jᵢ])^∨)[−e]. The sums are left DG modules (`directSumShifts`) and their graded character duals are right DG modules. The isomorphism is the identity on underlying characters (`dualShiftTransport`). Translating the indices reindexes the grading of the sum by e (`directSumShifts_grading_congr`) and the homogeneous character pieces by −e (`dualPiece_directSumShifts_congr`) without changing the carrier of the dual (`dualCarrier_directSumShifts_congr`); it multiplies the signed differential, and with it the dual differential, by (−1)ᵉ (`signedDifferential_directSumShifts_congr`, `dualD0_directSumShifts_congr`), exactly compensating for the shift sign. These checks make the character transport and its reverse DG maps.

With the presentation of ∏ᵢ A^∨[kᵢ] as the graded dual of ⨁ᵢ A[−kᵢ], the substitution jᵢ = −kᵢ, e = −c gives `DifferentialGradedModule.productDualShiftsShiftIso`: ∏ᵢ A^∨[kᵢ + c] ≅ (∏ᵢ A^∨[kᵢ])[c]. These are isomorphisms of DG modules, not equalities of graded dual subtypes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DualShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
