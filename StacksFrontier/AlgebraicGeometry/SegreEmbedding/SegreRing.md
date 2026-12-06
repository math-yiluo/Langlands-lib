# The diagonal grading of a Segre product

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.SegreRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring. In the polynomial ring on `X ⊕ Y`, the weights `weightLeft` and `weightRight` record the degrees in the left and right variables. The nth diagonal piece `gradePiece` is the intersection of the weighted homogeneous submodules of weight n for both weights. Their supremum, as a subalgebra, is the Segre product `segre`, and `grading n` is the nth piece pulled back to it. Multiplication adds common degrees (`gradePiece_mul_le`), and 1 lies in degree zero.

The diagonal pieces have disjoint monomial support by weighted degree and span the subalgebra by construction. They therefore give an internal direct sum (`grading_isInternal`, by comparing coefficients and by induction on the supremum). With the instance `gradingGradedMonoid`, this makes `grading` a graded algebra, `gradingGradedAlgebra` (a definition, not an instance).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.SegreProduct.mem_gradePiece`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
