# Commutativity of the section ring from trivial self-braiding

Module `StacksFrontier.AlgebraicGeometry.GradedSections.Braided`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category, `powAdd` combines two natural powers of L using the right unitor at degree zero and reassociation at the successor. In the braided case assume `HasTrivialSelfBraiding`, namely that the braiding of L with itself is the identity. The forward hexagon then shows that the braiding of L past a power of L is the structural crossing morphism `powSwap`, built from associators and unitors (`braiding_eq_powSwap`). With the left-successor formula `powAdd_succ_left` and the reverse hexagon, an induction on the left exponent shows that braiding two powers before applying `powAdd` agrees with applying `powAdd` and transporting along commutativity of addition (`braiding_comp_powAdd`).

The formula `mul_eq` expresses section multiplication as tensoring the two sections and applying `powAdd`. Naturality of the braiding gives `mul_comm'`, which exchanges homogeneous factors after transporting degrees. If the category is preadditive and tensoring on the right by L is additive, `instGCommRing` and `instCommRing` make the section ring a commutative graded ring and a commutative ring. A braiding alone would not do: in degrees 1 and 1, commutativity is the statement that the self-braiding of L is the identity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSections/Braided.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
