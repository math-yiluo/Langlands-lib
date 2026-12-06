# Graded tensor products of twists

Module `StacksFrontier.AlgebraicGeometry.ProjTwists.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`integerGrading` extends a nonnegative grading by zero in negative degrees, and `twistGrading` gives the shift with degree-i piece equal to the original degree-(i+n) piece. `tensorGrading` defines the degree-k subgroup of a tensor product to be generated additively by pure homogeneous tensors whose degrees sum to k.

The extension by zero preserves the degree rule for multiplication (`mul_mem_integerGrading`). Consequently `lid_mem_twistGrading` shows that multiplication, realized by the tensor unit isomorphism on the ring tensored with itself, sends degree i in the tensor of shifts a and b into degree i in shift a+b. The proof checks homogeneous pure tensors and extends additively (`map_mem_of_mem_tensorGrading`, for any linear map out of the tensor product). This is a result about grading pieces, not a sheaf-level tensor isomorphism.

The module docstring also announces the shifted grading M(n) of a graded module and degree preservation of the right unitor M ⊗ S(a) → M(a); these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwists/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 14 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.GradedModule.instVAddNatInt`, `Stacks.GradedModule.rid_mem_shiftedGrading`, `Stacks.GradedModule.shiftedGrading`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
