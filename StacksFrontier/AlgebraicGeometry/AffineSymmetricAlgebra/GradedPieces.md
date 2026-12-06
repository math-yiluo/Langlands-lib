# Integer-graded pieces of a symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.AffineSymmetricAlgebra.GradedPieces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an R-module M over a commutative ring, `Stacks.SymGraded.gradedPiece` extends the homogeneous pieces of `Sym_R(M)` from `ℕ` to `ℤ` by zero in negative degree. Degree zero is spanned by 1 (`gradedPiece_zero`, `oneG`), and the image of M lands in degree one, giving `ιG`.

The product of elements in degrees `i, j` lies in degree `i + j` (`mul_mem_gradedPiece`): for nonnegative degrees the pieces are powers of the degree-one submodule; if either degree is negative its element is zero. `symMulₗ` packages that product as a bilinear map of pieces. These definitions supply pieces and operations, not a direct-sum decomposition; the base change of bilinear maps and the transport across a degree equality announced in the module docstring are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.1 | `gradedPiece` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineSymmetricAlgebra/GradedPieces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 11 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.baseChangeBil`, `Stacks.SymGraded.baseChangeBil_tmul`, `Stacks.SymGraded.gradedPiece_natCast`, `Stacks.SymGraded.gradedPiece_negSucc`, `Stacks.SymGraded.heq_tensor_of_eq`, `Stacks.SymGraded.symMulₗ_comm_one`, `Stacks.SymGraded.tensorCongr`, `Stacks.SymGraded.tensorCongr_self`, `Stacks.SymGraded.tensorCongr_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
