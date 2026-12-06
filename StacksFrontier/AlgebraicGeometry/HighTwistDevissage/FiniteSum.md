# Vanishing on finite biproducts

Module `StacksFrontier.AlgebraicGeometry.HighTwistDevissage.FiniteSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive category, `Stacks.HighTwistDevissage.isZero_biproduct` proves that a finite biproduct of zero objects is zero: its identity is a finite sum of composites through those objects. An additive functor F between preadditive categories preserves finite biproducts; `isZero_obj_biproduct` thus gives F(⊕ᵢ Xᵢ) = 0 as a zero object when each F(Xᵢ) is zero and the indicated biproducts exist. `isZero_obj_of_isBilimit` formulates the same result for the vertex of a supplied bilimit bicone (the biproduct of the images F(Xᵢ) is still assumed), by the uniqueness isomorphism. In all three the index type is a finite type in the lowest universe `Type`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HighTwistDevissage/FiniteSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
