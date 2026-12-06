# The graded ring of sections of tensor powers

Module `StacksFrontier.AlgebraicGeometry.GradedSections.Monoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object L of a monoidal category, `powSections L n` is the type of morphisms `𝟙_ C ⟶ L ^⊗ n` from the tensor unit to the iterated tensor power `Stacks.TensorPowers.natTensorPow L n`. Given a section s of degree n, `mulMap s m` whiskers s on the right by m copies of L, a morphism `L ^⊗ m ⟶ L ^⊗ (n + m)` with no transport of degrees. The product `mul` is the composite of a degree-m section with this map. The identity of the tensor unit is the degree-zero unit; `instGMonoid` needs no additivity. Induction on the number of tensor factors gives `mulMap_mul`, with transport along associativity of addition of degrees.

If the category is preadditive and tensoring on the right by L is additive, composition and `mulMap_add` provide distributivity. The direct sum `sectionRing` is then a graded ring (`instGRing`) and a ring (`instRing`). No commutativity is asserted in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSections/Monoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GradedSections.gMul_def`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
