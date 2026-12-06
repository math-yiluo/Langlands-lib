# Symmetric algebras as relative Proj data

Module `StacksFrontier.AlgebraicGeometry.SymmetricSituation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded presheaf algebra with commuting homogeneous products, `mul_comm_sheafify` transfers commutativity to sheafification along a locally bijective morphism of coefficient presheaves under the stated weak sheafification assumptions. On a cover both factors lift to presheaf sections, their products commute there, and separatedness identifies the sheaf sections after reindexing the two product degrees.

For a module sheaf over a commutative ring sheaf, `mul_comm_sheafifiedSymmetricAlgebra` applies this to the symmetric algebra. `isZero_sheafifiedSymmetricAlgebra_piece_of_neg` gives zero objects in negative degrees. With binary products and abelian-group sheafification on the site and its slices (with the local-bijectivity condition on slices), `isQuasicoherent_sheafifiedSymmetricAlgebra_piece` reduces quasi-coherence in every integer degree to the nonnegative degrees, since the negative pieces are zero.

On a scheme X, `symmetricSituation` packages the symmetric algebra of F as a relative Proj situation using exactly that nonnegative quasi-coherence input. The construction itself does not prove quasi-coherence of those pieces.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricSituation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
