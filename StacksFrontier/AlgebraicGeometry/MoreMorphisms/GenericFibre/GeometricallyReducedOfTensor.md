# Geometric reducedness from an algebraic closure

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyReducedOfTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field K, commutative K-algebra L and an algebraic closure K̄ of K, `Algebra.isGeometricallyReduced_of_isDomain_tensor_isAlgClosure` shows that L is geometrically reduced over K if L ⊗_K K̄ is a domain. The tensor product is then reduced, and symmetry of the tensor product puts this in the form of the algebraic-closure criterion for geometric reducedness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricallyReducedOfTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
