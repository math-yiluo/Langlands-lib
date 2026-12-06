# Differential graded actions and presentations of endomorphism algebras

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, a DG R-algebra A and a cochain complex M of R-modules in the universe of R, a left action of A on M, `DifferentialGradedAlgebra.LeftAction`, consists of R-linear maps Aⁿ → Cochainⁿ(M,M) that take the unit to the identity, take products to composition in the left-action order, and intertwine d with the graded commutator differential δ.

An endomorphism algebra of M, `CochainComplex.EndomorphismDGA`, packages a DG algebra with R-linear equivalences from its degree-n pieces to Cochainⁿ(M,M) satisfying the same compatibility. There is no sign in multiplying the cochains; the graded sign enters in δ. The source algebra of a left action may have its own universe, while the algebra field of the endomorphism presentation lives in the module universe of M.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
