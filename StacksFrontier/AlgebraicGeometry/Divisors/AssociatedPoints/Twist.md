# Associated points are unchanged by an invertible twist

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Twist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any module sheaf `F` on a scheme and invertible module sheaf `L`, `associatedPoints_tensorObj_eq_of_isInvertible` gives `Ass(F ⊗ L) = Ass(F)`. At each point, tensor-product stalks are identified with tensor products of stalks. Choosing a rank-one trivialization of the stalk of `L` yields an 𝒪_{X,x}-linear isomorphism with the stalk of `F`, `tensorInvertibleStalkEquiv`. The isomorphism preserves element annihilators; in particular the maximal ideal of the local ring is an annihilator in one stalk exactly when it is in the other, which is the pointwise form `isAssociatedPoint_tensorObj_iff_of_isInvertible`. No coherence or quasi-coherence is assumed.

The theorem `associatedPoints_tensorModules_eq_of_isInvertibleModule` gives the same equality for the tensor product and the notion of invertibility used in twists of relatively very ample sheaves. The pointwise isomorphism depends on the choice of trivialization; the equality of associated-point sets does not.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Twist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
