# The endomorphism differential graded algebra of an object

Module `StacksFrontier.CategoryTheory.DifferentialGraded.EndomorphismAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object `x` of a differential graded category `A` over a commutative ring `R`, `endAlgebra A x` is a differential graded `R`-algebra with underlying module `endTotal A x`, the direct sum `⨁ n, A.Hom x x n` of the homogeneous endomorphism modules (`endAlgebra_A`). Multiplication is composition (`endTotal_of_mul_of`), the unit is the identity of `x` in degree `0` (`endTotal_one_eq`), and `r ∈ R` acts as `r • A.id x`; the graded ring and algebra structures are `endGRing` and `endGAlgebra`, and the grading is the tautological grading of the direct sum (`endAlgebra_grading`).

The differential `endDifferential` sends a homogeneous `f` of degree `n` to `A.d f` in degree `n + 1` (`endDifferential_of`, `endAlgebra_d`). Its square is zero because `A.d (A.d f) = 0`, and the Leibniz rule of the algebra, with sign `(-1)^m` for `f` of degree `m`, is the Leibniz rule of `A`; the degree bookkeeping uses `comp_cast`, `comp_heq` and `endOf_comp_degree`, which say that composition depends on the proof of the degree equality only up to transport.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/DifferentialGraded/EndomorphismAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
