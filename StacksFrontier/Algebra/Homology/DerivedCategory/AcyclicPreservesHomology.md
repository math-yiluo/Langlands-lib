# Acyclic terms and preservation of homology

Module `StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicPreservesHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a left exact additive functor G between abelian categories, the source having enough injectives, right acyclicity is the library's `stacksRightAcyclic` (Tag 0157). The short-complex lemma `CategoryTheory.Functor.rightAcyclic_cycles_and_preservesLeftHomologyOf` tests acyclicity on a kernel of the map to cycles, the incoming object, and homology. It concludes acyclicity of the cycles and preservation of left homology, using the short exact sequences for boundaries and cycles. In a natural-number-indexed cochain complex whose terms and cohomology are right acyclic, induction from the initial zero boundary supplies this test in every degree (`rightAcyclic_cycles_and_preservesLeftHomologyOf_sc`). A separate result, `isZero_rightDerivedPlus_of_neg`, shows, without left exactness, that the bounded-below right derived functors vanish in negative degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/AcyclicPreservesHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
